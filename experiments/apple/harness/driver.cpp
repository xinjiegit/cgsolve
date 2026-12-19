#include "blocked_api.hpp"
// Benchmark driver: our solver (arms candidate/core/plain) and the tuned vendor QR/LU
// configurations (arms qr/geqr/geqrt/gels/lu), one solve per process invocation.
// Usage: bench <raw> <n> <bits> <arm> <repeats> <solution_out>
// Environment: LAPACK_BACKEND / OPENBLAS_LIBRARY select the vendor library (backend.hpp),
// QR_BLOCK sets the GEQRT block size, CG_LD_POLICY=padded rounds the leading dimension up
// to a 64-byte multiple before adding the usual 64-byte pad, CG_SKIP_WARMUP=1 omits the
// warmup solve.
#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#include <CommonCrypto/CommonDigest.h>
#include <pthread.h>
#include <sys/qos.h>
#include <mach/mach_time.h>
#include <time.h>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <sstream>
#include <vector>
#include <string>
#include <algorithm>
#include "stable_qr.hpp"
#include "kernels.hpp"
#include "io_kernels.hpp"
using namespace stable_qr::detail;
using I=__LAPACK_int;
#include "backend.hpp"
#include "harness_api.hpp"
template<class T> std::string hash(const std::vector<T>& v) {
    unsigned char out[CC_SHA256_DIGEST_LENGTH];CC_SHA256_CTX ctx;CC_SHA256_Init(&ctx);
    const unsigned char* p=reinterpret_cast<const unsigned char*>(v.data());size_t left=v.size()*sizeof(T);
    while(left){auto k=static_cast<CC_LONG>(std::min(left,size_t(1)<<28));CC_SHA256_Update(&ctx,p,k);p+=k;left-=k;}
    CC_SHA256_Final(out,&ctx);std::ostringstream s;for(auto c:out)s<<std::hex<<std::setw(2)<<std::setfill('0')<<int(c);return s.str();
}
double cpu_time(){timespec t;clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&t);return double(t.tv_sec)+double(t.tv_nsec)*1e-9;}
template<class T> int run(int argc,char**argv){
    const std::string requested=argv[4];
    if(requested=="qr"||requested=="gels"||requested=="geqr"||requested=="geqrt"||requested=="lu"){
        auto&vendor=backend();
        if(vendor.kind=="modern"||vendor.kind=="legacy"){
            auto set=(decltype(&BLASSetThreading))vendor.symbol("BLASSetThreading",true);
            auto get=(decltype(&BLASGetThreading))vendor.symbol("BLASGetThreading",true);
            if(set(BLAS_THREADING_MULTI_THREADED)!=0||get()!=BLAS_THREADING_MULTI_THREADED)throw std::runtime_error("BLAS threading");
        }
    }
    const I n=std::stoi(argv[2]),pad=I(64/sizeof(T));const bool padded=std::getenv("CG_LD_POLICY")&&std::string(std::getenv("CG_LD_POLICY"))=="padded";const I ld=padded?((n+pad-1)/pad)*pad+pad:n+pad;const std::string arm=argv[4];const int repeats=std::stoi(argv[5]);
    const T guard=T(12345.25);std::vector<T> raw(size_t(n)*n+n),a(size_t(ld)*n,guard),b(ld,guard),x(ld,guard),factor(size_t(ld)*n,guard),tau(n);std::vector<I> ipiv(n);
    std::ifstream in(argv[1],std::ios::binary);in.read(reinterpret_cast<char*>(raw.data()),std::streamsize(raw.size()*sizeof(T)));if(!in||in.peek()!=EOF)throw std::runtime_error("input length");
    auto reset=[&](){std::fill(a.begin(),a.end(),guard);std::fill(factor.begin(),factor.end(),guard);std::fill(b.begin(),b.end(),guard);std::fill(x.begin(),x.end(),guard);
        for(I j=0;j<n;++j)std::copy_n(raw.data()+size_t(j)*n,n,a.data()+size_t(j)*ld);std::copy_n(raw.data()+size_t(n)*n,n,b.data());};reset();
    I info=0,lwork=1;T query1=0,query2=0;
    if(arm=="qr"){Lapack<T>::qr(n,a.data(),ld,tau.data(),&query1,-1,info);if(info)throw std::runtime_error("QR query");Lapack<T>::qb(n,a.data(),ld,tau.data(),b.data(),&query2,-1,info);if(info)throw std::runtime_error("ORMQR query");lwork=I(std::max(query1,query2));}
    I tsize=0,nb=std::min<I>(n,std::getenv("QR_BLOCK")?std::atoi(std::getenv("QR_BLOCK")):64);std::vector<T> compact;
    if(arm=="geqr"){
        T tq[5]{};Lapack<T>::geqr(n,a.data(),ld,tq,-1,&query1,-1,info);if(info)throw std::runtime_error("GEQR query");
        tsize=I(tq[0]);compact.resize(tsize);std::copy_n(tq,5,compact.data());lwork=I(query1);
        Lapack<T>::gemqr(n,a.data(),ld,compact.data(),tsize,b.data(),&query2,-1,info);if(info)throw std::runtime_error("GEMQR query");lwork=std::max(lwork,I(query2));
    }
    if(arm=="geqrt"){if(nb<1)throw std::runtime_error("invalid block size");compact.resize(size_t(nb)*n);lwork=nb*n;}
    if(arm=="gels"){Lapack<T>::gels(n,a.data(),ld,b.data(),&query1,-1,info);if(info)throw std::runtime_error("GELS query");lwork=I(query1);}
    std::vector<T> work(lwork);mach_timebase_info_data_t tb;mach_timebase_info(&tb);
    int qos=pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE,0);
    unsigned long long fpcr=0;asm volatile("mrs %0, fpcr":"=r"(fpcr));
    if((fpcr & ((1ull<<24)|(3ull<<22)))!=0)throw std::runtime_error("unexpected FPCR rounding/FTZ");
    std::vector<unsigned long long> attempts,transformed,accepted,fallback,gemms;
    std::vector<std::string> hashes,fhashes;std::vector<double> walls,cpus;std::vector<int> statuses,oks;
    // Structured-input flag for reporting and the "plain" arm, computed outside the clocks.
    // The default arm reaches the structured path through solve_f32/f64 itself.
    bool special=false;
    if(arm!="core"){if constexpr(std::is_same_v<T,float>)special=stable_qr::harness::is_structured_f32(n,a.data(),ld);
        else special=stable_qr::harness::is_structured_f64(n,a.data(),ld);}
    for(int rep=(repeats>0?(std::getenv("CG_SKIP_WARMUP")&&std::string(std::getenv("CG_SKIP_WARMUP"))=="1"?0:-1):0);rep<(repeats>0?repeats:1);++rep){reset();info=0;
        const double c0=cpu_time();auto t0=mach_absolute_time();
        if(arm=="qr"){Lapack<T>::qr(n,a.data(),ld,tau.data(),work.data(),lwork,info);if(!info)Lapack<T>::qb(n,a.data(),ld,tau.data(),b.data(),work.data(),lwork,info);if(!info)Lapack<T>::tr(n,a.data(),ld,b.data(),info);}
        else if(arm=="geqr"){Lapack<T>::geqr(n,a.data(),ld,compact.data(),tsize,work.data(),lwork,info);if(!info)Lapack<T>::gemqr(n,a.data(),ld,compact.data(),tsize,b.data(),work.data(),lwork,info);if(!info)Lapack<T>::tr(n,a.data(),ld,b.data(),info);}
        else if(arm=="geqrt"){Lapack<T>::geqrt(n,a.data(),ld,compact.data(),nb,work.data(),info);if(!info)Lapack<T>::gemqrt(n,a.data(),ld,compact.data(),nb,b.data(),work.data(),info);if(!info)Lapack<T>::tr(n,a.data(),ld,b.data(),info);}
        else if(arm=="gels")Lapack<T>::gels(n,a.data(),ld,b.data(),work.data(),lwork,info);
        else if(arm=="lu"){Lapack<T>::lu(n,a.data(),ld,ipiv.data(),info);if(!info)Lapack<T>::ls(n,a.data(),ld,ipiv.data(),b.data(),info);}
        else if constexpr(std::is_same_v<T,float>){
            if(arm=="core")info=stable_qr::harness::solve_general_f32(n,a.data(),ld,b.data(),x.data(),factor.data(),ld);
            else if(arm=="plain"&&special)info=stable_qr::harness::solve_structured_plain_f32(n,a.data(),ld,b.data(),x.data(),factor.data(),ld);
            else info=stable_qr::solve_f32(n,a.data(),ld,b.data(),x.data(),factor.data(),ld);
        }else{
            if(arm=="core")info=stable_qr::harness::solve_general_f64(n,a.data(),ld,b.data(),x.data(),factor.data(),ld);
            else if(arm=="plain"&&special)info=stable_qr::harness::solve_structured_plain_f64(n,a.data(),ld,b.data(),x.data(),factor.data(),ld);
            else info=stable_qr::solve_f64(n,a.data(),ld,b.data(),x.data(),factor.data(),ld);
        }
        auto t1=mach_absolute_time();const double c1=cpu_time();
        auto cs=cg_blocked::stats;attempts.push_back(cs.attempted);transformed.push_back(cs.transformed);accepted.push_back(cs.accepted);fallback.push_back(cs.fallback);gemms.push_back(cs.gemms);
        const bool vendor=(arm=="qr"||arm=="lu"||arm=="gels"||arm=="geqr"||arm=="geqrt");const auto& out=vendor?b:x;const auto& fac=vendor?a:factor;bool ok=info==0;
        for(I i=0;i<n;++i)ok=ok&&finite(out[i]);for(I j=0;j<n;++j){for(I i=0;i<n;++i)ok=ok&&finite(fac[i+j*ld]);for(I i=n;i<ld;++i)if(fac[i+j*ld]!=guard)throw std::runtime_error("factor padding");}
        for(I i=n;i<ld;++i)if(out[i]!=guard)throw std::runtime_error("solution padding");
        // Candidate input preservation and all external padding are checked outside clocks.
        if(!vendor){for(I j=0;j<n;++j)for(I i=0;i<n;++i)if(bits(a[i+j*ld])!=bits(raw[i+j*n]))throw std::runtime_error("input mutation");}
        hashes.push_back(hash(std::vector<T>(out.begin(),out.begin()+n)));fhashes.push_back(hash(fac));statuses.push_back(info);oks.push_back(ok);
        if(rep>=0){walls.push_back(double(t1-t0)*double(tb.numer)/double(tb.denom)*1e-9);cpus.push_back(c1-c0);}
        if(rep==(repeats>0?repeats-1:0)){std::ofstream f(argv[6],std::ios::binary);f.write(reinterpret_cast<const char*>(out.data()),n*sizeof(T));if(!f)throw std::runtime_error("output write");}
    }
    auto array=[](const auto& v){std::cout<<'[';for(size_t k=0;k<v.size();++k){if(k)std::cout<<',';std::cout<<v[k];}std::cout<<']';};
    auto strings=[](const auto& v){std::cout<<'[';for(size_t k=0;k<v.size();++k){if(k)std::cout<<',';std::cout<<'"'<<v[k]<<'"';}std::cout<<']';};
    std::cout<<std::setprecision(17)<<"{\"attempted\":";array(attempts);std::cout<<",\"transformed\":";array(transformed);std::cout<<",\"accepted\":";array(accepted);std::cout<<",\"fallback\":";array(fallback);std::cout<<",\"gemms\":";array(gemms);std::cout<<",\"wall_s\":";array(walls);std::cout<<",\"cpu_s\":";array(cpus);std::cout<<",\"status\":";array(statuses);std::cout<<",\"success\":";array(oks);std::cout<<",\"solution_hashes\":";strings(hashes);std::cout<<",\"factor_hashes\":";strings(fhashes);std::cout<<",\"structural\":"<<(special?"true":"false")<<",\"qos_status\":"<<qos<<",\"fpcr\":"<<fpcr<<"}\n";return 0;
}
int main(int argc,char**argv){try{if(argc!=7)throw std::runtime_error("usage: raw n bits arm repeats solution");return std::stoi(argv[3])==32?run<float>(argc,argv):run<double>(argc,argv);}catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 2;}}
