#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#include <CommonCrypto/CommonDigest.h>
#include <mach/mach_time.h>
#include <pthread.h>
#include <sys/qos.h>
#include <fstream>
#include <vector>
#include <iostream>
#include <sstream>
#include <iomanip>
#include <cmath>
#include <algorithm>
using I=__LAPACK_int;
#include "backend.hpp"
template<class T>std::string hash(const std::vector<T>&x){unsigned char h[CC_SHA256_DIGEST_LENGTH];CC_SHA256(x.data(),CC_LONG(x.size()*sizeof(T)),h);std::ostringstream s;for(auto c:h)s<<std::hex<<std::setfill('0')<<std::setw(2)<<int(c);return s.str();}
template<class T>int run(char**v){
 I n=std::stoi(v[2]),ld=n;int reps=std::stoi(v[4]);std::string out=v[5];
 std::vector<T>raw(size_t(n)*n+n),a(size_t(n)*n),b(n);std::vector<I>piv(n);
 std::ifstream f(v[1],std::ios::binary);f.read((char*)raw.data(),raw.size()*sizeof(T));if(!f||f.peek()!=EOF)throw std::runtime_error("input length");
 if(backend().kind!="modern")throw std::runtime_error("requires modern Accelerate");
 unsigned long long fpcr;asm volatile("mrs %0, fpcr":"=r"(fpcr));if(fpcr&((1ull<<24)|(3ull<<22)))throw std::runtime_error("FPCR");
 int qos=pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE,0);mach_timebase_info_data_t tb;mach_timebase_info(&tb);
 std::cout<<std::setprecision(17)<<"{\"fpcr\":"<<fpcr<<",\"qos_status\":"<<qos<<",\"calls\":[";
 for(int rep=reps>0?(std::getenv("CG_SKIP_WARMUP")&&std::string(std::getenv("CG_SKIP_WARMUP"))=="1"?0:-1):0;rep<(reps>0?reps:1);++rep){
  std::copy_n(raw.data(),a.size(),a.data());std::copy_n(raw.data()+a.size(),n,b.data());I fi=0,si=0;
  auto t0=mach_absolute_time();Lapack<T>::lu(n,a.data(),ld,piv.data(),fi);if(!fi)Lapack<T>::ls(n,a.data(),ld,piv.data(),b.data(),si);auto t1=mach_absolute_time();
  bool finite=true,ff=true;for(T x:b)finite=finite&&std::isfinite(x);for(T x:a)ff=ff&&std::isfinite(x);
  std::string name=out+".call"+std::to_string(rep)+".raw";std::ofstream save(name,std::ios::binary);save.write((char*)b.data(),n*sizeof(T));if(!save)throw std::runtime_error("output write");
  if(rep!=(reps>0?(std::getenv("CG_SKIP_WARMUP")&&std::string(std::getenv("CG_SKIP_WARMUP"))=="1"?0:-1):0))std::cout<<',';
  std::cout<<"{\"index\":"<<rep<<",\"timed\":"<<(rep>=0&&reps>0?"true":"false")<<",\"getrf_info\":"<<fi<<",\"getrs_info\":"<<(fi?"null":std::to_string(si))<<",\"finite\":"<<(finite?"true":"false")<<",\"factor_finite\":"<<(ff?"true":"false")<<",\"valid\":"<<(!fi&&!si&&finite&&ff?"true":"false")<<",\"wall_s\":"<<double(t1-t0)*tb.numer/tb.denom*1e-9<<",\"solution_sha256\":\""<<hash(b)<<"\",\"solution\":\""<<name<<"\"}";
 }
 std::cout<<"]}\n";return 0;
}
int main(int argc,char**v){try{if(argc!=6)throw std::runtime_error("raw n bits repeats output_prefix");return std::stoi(v[3])==32?run<float>(v):run<double>(v);}catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 2;}}
