#include "blocked_api.hpp"
// Benchmark driver of the direct reference build (see solver/apple/README.md).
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
template<class T> std::string hash(const std::vector<T>& v) {
    unsigned char out[CC_SHA256_DIGEST_LENGTH];CC_SHA256_CTX ctx;CC_SHA256_Init(&ctx);
    const unsigned char* p=reinterpret_cast<const unsigned char*>(v.data());size_t left=v.size()*sizeof(T);
    while(left){auto k=static_cast<CC_LONG>(std::min(left,size_t(1)<<28));CC_SHA256_Update(&ctx,p,k);p+=k;left-=k;}
    CC_SHA256_Final(out,&ctx);std::ostringstream s;for(auto c:out)s<<std::hex<<std::setw(2)<<std::setfill('0')<<int(c);return s.str();
}
double cpu_time(){timespec t;clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&t);return double(t.tv_sec)+double(t.tv_nsec)*1e-9;}
namespace stable_qr::detail {
template<class T> UInt<T> largest_input(const T*A,std::size_t n,std::size_t ld){
    UInt<T> largest=0;
    if constexpr(sizeof(T)==4){
        auto maximum=vdupq_n_u32(0),mask=vdupq_n_u32(~sign_mask<T>);
        for(std::size_t j=0;j<n;++j){std::size_t i=0;const T*col=A+j*ld;
            for(;i+4<=n;i+=4)maximum=vmaxq_u32(maximum,vandq_u32(vreinterpretq_u32_f32(vld1q_f32(col+i)),mask));
            for(;i<n;++i)largest=std::max(largest,bits(col[i])&~sign_mask<T>);
        }
        return std::max(largest,vmaxvq_u32(maximum));
    }else{
        auto maximum=vdupq_n_u64(0),mask=vdupq_n_u64(~sign_mask<T>);
        for(std::size_t j=0;j<n;++j){std::size_t i=0;const T*col=A+j*ld;
            for(;i+2<=n;i+=2){auto v=vandq_u64(vreinterpretq_u64_f64(vld1q_f64(col+i)),mask);
                maximum=vbslq_u64(vcgtq_u64(v,maximum),v,maximum);}
            for(;i<n;++i)largest=std::max(largest,bits(col[i])&~sign_mask<T>);
        }
        return std::max(largest,std::max(vgetq_lane_u64(maximum,0),vgetq_lane_u64(maximum,1)));
    }
}
}
template<class T> bool recognized(I n,const T*a,I ld){
    if(n<32)return false;
    for(I j=0;j<n;++j){
        if(!equal_span(a+j*ld,std::size_t(j+1),a[j+j*ld]))return false;
        if(j+2<n&&!equal_span(a+j*ld+j+2,std::size_t(n-j-2),T(0)))return false;
    }
    return true;
}
template<class T> T subtract(T a,T b){return stable_qr::detail::sub(a,b);}
template<class T> int structural(I n,const T*a,I ld,const T*b,T*x,T*factor,bool plain){
    auto largest=largest_input(a,std::size_t(n),std::size_t(ld));
    if(largest>=exponent_mask<T>)return -3;
    for(I i=0;i<n;++i){if(!finite(b[i]))return -3;largest=std::max(largest,bits(b[i])&~sign_mask<T>);}
    int shift=0;if(largest){int e=binary_exponent(word<T>(largest));if(e>Format<T>::preparation_limit||e<-Format<T>::preparation_limit)shift=-e;}
    // Check reverse scaling on every input, including repeated upper entries.
    if(shift!=0)for(I j=0;j<n;++j)for(I i=0;i<n;++i){T t;if(!exact_input_scale(a[i+j*ld],shift,t))return -3;}
    std::vector<T> rhs(n),sub(n);std::vector<Pair<T>> diag(n),c(n);
    for(I i=0;i<n;++i)if(!exact_input_scale(b[i],shift,rhs[i]))return -3;
    for(I i=0;i<n;++i){T d;if(!exact_input_scale(a[i+i*ld],shift,d))return -3;
        if(i+1<n&&!exact_input_scale(a[i+1+i*ld],shift,sub[i]))return -3;
        if(i+1<n){diag[i]=plain?Pair<T>{subtract(d,sub[i]),0}:fast_sum(d,-sub[i]);c[i]=plain?Pair<T>{subtract(rhs[i],rhs[i+1]),0}:fast_sum(rhs[i],-rhs[i+1]);}
        else {diag[i]={d,0};c[i]={rhs[i],0};}
        if(diag[i].high==0)return i+1;
    }
    for(I j=0;j<n;++j){for(I i=0;i<n;++i)factor[i+j*ld]=0;factor[j+j*ld]=diag[j].high;if(j+1<n)factor[j+1+j*ld]=sub[j];}
    for(I i=0;i<n;++i){auto z=c[i];if(i>0){if(plain)z={fma(-sub[i-1],x[i-1],z.high),0};else z=correct(-sub[i-1],Pair<T>{x[i-1],0},z);}
        x[i]=plain?divide(z.high,diag[i].high):corrected_quotient(diag[i],z);if(!finite(x[i]))return -2;}
    return 0;
}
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
    const I n=std::stoi(argv[2]),ld=n+I(64/sizeof(T));const std::string arm=argv[4];const int repeats=std::stoi(argv[5]);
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
    std::vector<std::string> hashes,fhashes;std::vector<double> walls,cpus;std::vector<int> statuses,oks;bool special=false;
    for(int rep=(repeats>0?-1:0);rep<(repeats>0?repeats:1);++rep){reset();info=0;
        const double c0=cpu_time();auto t0=mach_absolute_time();
        if(arm=="qr"){Lapack<T>::qr(n,a.data(),ld,tau.data(),work.data(),lwork,info);if(!info)Lapack<T>::qb(n,a.data(),ld,tau.data(),b.data(),work.data(),lwork,info);if(!info)Lapack<T>::tr(n,a.data(),ld,b.data(),info);}
        else if(arm=="geqr"){Lapack<T>::geqr(n,a.data(),ld,compact.data(),tsize,work.data(),lwork,info);if(!info)Lapack<T>::gemqr(n,a.data(),ld,compact.data(),tsize,b.data(),work.data(),lwork,info);if(!info)Lapack<T>::tr(n,a.data(),ld,b.data(),info);}
        else if(arm=="geqrt"){Lapack<T>::geqrt(n,a.data(),ld,compact.data(),nb,work.data(),info);if(!info)Lapack<T>::gemqrt(n,a.data(),ld,compact.data(),nb,b.data(),work.data(),info);if(!info)Lapack<T>::tr(n,a.data(),ld,b.data(),info);}
        else if(arm=="gels")Lapack<T>::gels(n,a.data(),ld,b.data(),work.data(),lwork,info);
        else if(arm=="lu"){Lapack<T>::lu(n,a.data(),ld,ipiv.data(),info);if(!info)Lapack<T>::ls(n,a.data(),ld,ipiv.data(),b.data(),info);}
        else {special=(arm!="core"&&recognized(n,a.data(),ld));
            if(special) info=structural(n,a.data(),ld,b.data(),x.data(),factor.data(),arm=="plain");
            else if constexpr(std::is_same_v<T,float>)info=stable_qr::solve_f32(n,a.data(),ld,b.data(),x.data(),factor.data(),ld);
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
