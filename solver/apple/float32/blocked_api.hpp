#pragma once
#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#include <dlfcn.h>
#include <bit>
#include <atomic>
#include <cstdio>
#include <cstring>
#include "sme_products25_4za.hpp"
#include "sme_batch4_cols25.hpp"
#include "sme_batch_fixed12825.hpp"
#include <sys/sysctl.h>
#include <cstdlib>
// Optional OpenBLAS used only by an earlier GEMM-based blocked variant, not by Algorithm 1's
// elimination path; taken from CG_OPENBLAS_DYLIB if set.
inline const char* cg_openblas_path() noexcept {
 const char* p = std::getenv("CG_OPENBLAS_DYLIB"); return p ? p : "libscipy_openblas.dylib";
}
// Dynamic lookup is completed by the calling thread before workers start.
namespace cg_blocked {
struct Api {
 decltype(&cblas_sgemm) gemm=nullptr;
 bool sme_products25=false;
 decltype(&cblas_strmm) strmm=nullptr;
 decltype(&cblas_strsm) strsm=nullptr;
 decltype(&cblas_dgemm) dgemm=nullptr;
 int(*double_threads)()=nullptr;
 char*(*double_config)()=nullptr;
 mutable std::atomic<bool> double_logged{false};
 decltype(&cblas_dtrmm) dtrmm=nullptr;
 decltype(&cblas_dtrsm) dtrsm=nullptr;
 decltype(&BLASSetThreading) set=nullptr;
 decltype(&BLASGetThreading) get=nullptr;
 Api() noexcept {
  auto*h=dlopen("/System/Library/Frameworks/Accelerate.framework/Accelerate",RTLD_NOW|RTLD_LOCAL);
  if(!h)return;
  int sme2_25=0,f32_25=0;std::size_t sme2_bytes25=sizeof(sme2_25),f32_bytes25=sizeof(f32_25);
  const bool os_sme25=sysctlbyname("hw.optional.arm.FEAT_SME2",&sme2_25,&sme2_bytes25,nullptr,0)==0&&
    sme2_bytes25==sizeof(sme2_25)&&sme2_25==1&&
    sysctlbyname("hw.optional.arm.SME_F32F32",&f32_25,&f32_bytes25,nullptr,0)==0&&
    f32_bytes25==sizeof(f32_25)&&f32_25==1;
  sme_products25=os_sme25&&cg_sme_products25::available();
  // Float32 SGEMM is resolved from the pinned OpenBLAS handle below.
  static_assert(sizeof(int)==4);
  auto*oh=dlopen(cg_openblas_path(),RTLD_NOW|RTLD_LOCAL);
  if(oh){
   gemm=reinterpret_cast<decltype(gemm)>(dlsym(oh,"scipy_cblas_sgemm"));
   dgemm=reinterpret_cast<decltype(dgemm)>(dlsym(oh,"scipy_cblas_dgemm"));
   double_threads=reinterpret_cast<decltype(double_threads)>(dlsym(oh,"scipy_openblas_get_num_threads"));
   double_config=reinterpret_cast<decltype(double_config)>(dlsym(oh,"scipy_openblas_get_config"));
  }
  strmm=reinterpret_cast<decltype(strmm)>(dlsym(h,"cblas_strmm$NEWLAPACK"));
  strsm=reinterpret_cast<decltype(strsm)>(dlsym(h,"cblas_strsm$NEWLAPACK"));
  dtrmm=reinterpret_cast<decltype(dtrmm)>(dlsym(h,"cblas_dtrmm$NEWLAPACK"));
  dtrsm=reinterpret_cast<decltype(dtrsm)>(dlsym(h,"cblas_dtrsm$NEWLAPACK"));
  set=reinterpret_cast<decltype(set)>(dlsym(h,"BLASSetThreading"));
  get=reinterpret_cast<decltype(get)>(dlsym(h,"BLASGetThreading"));
 }
 template<class T,class Order,class Trans>
 void product(Order order,Trans ta,Trans tb,int m,int n,int k,double alpha,
              const T*a,int lda,const T*b,int ldb,double beta,T*c,int ldc)const{
  if constexpr(sizeof(T)==4)gemm(order,ta,tb,m,n,k,float(alpha),a,lda,b,ldb,float(beta),c,ldc);
  else dgemm(order,ta,tb,m,n,k,alpha,a,lda,b,ldb,beta,c,ldc);
 }
 template<class T,class Order,class Side,class Uplo,class Trans,class Diag>
 void basis_trmm(Order order,Side side,Uplo uplo,Trans trans,Diag diag,int m,int n,
                 double alpha,const T*a,int lda,T*b,int ldb)const{
  if constexpr(sizeof(T)==4)strmm(order,side,uplo,trans,diag,m,n,float(alpha),a,lda,b,ldb);
  else dtrmm(order,side,uplo,trans,diag,m,n,alpha,a,lda,b,ldb);
 }
 template<class T,class Order,class Side,class Uplo,class Trans,class Diag>
 void basis_trsm(Order order,Side side,Uplo uplo,Trans trans,Diag diag,int m,int n,
                 double alpha,const T*a,int lda,T*b,int ldb)const{
  if constexpr(sizeof(T)==4)strsm(order,side,uplo,trans,diag,m,n,float(alpha),a,lda,b,ldb);
  else dtrsm(order,side,uplo,trans,diag,m,n,alpha,a,lda,b,ldb);
 }
 bool valid64()const noexcept{
  const int threads=double_threads?double_threads():-1;
  const char*config=double_config?double_config():nullptr;
  const bool abi_ok=config&&std::strstr(config,"OpenBLAS")&&!std::strstr(config,"USE64BITINT");
  const bool ok=valid()&&dgemm&&dtrmm&&dtrsm&&abi_ok&&threads==1;
  if(!double_logged.exchange(true,std::memory_order_relaxed))
   std::fprintf(stderr,"CG_BASIS_GEMM backend=OpenBLAS library=%s threads=%d valid=%d config=%s\n",
     cg_openblas_path(),threads,int(ok),config?config:"unavailable");
  return ok;
 }
 bool valid()const noexcept{
  const int threads=double_threads?double_threads():-1;
  const char*config=double_config?double_config():nullptr;
  const bool abi_ok=config&&std::strstr(config,"OpenBLAS")&&!std::strstr(config,"USE64BITINT");
  return gemm&&strmm&&strsm&&set&&get&&abi_ok&&threads==1;
 }
};
inline Api&api(){static Api a;return a;}
struct ThreadMode {
 Api&a;BLAS_THREADING old;bool ok;
 explicit ThreadMode(Api&v):a(v),old(a.get()),ok(a.set(BLAS_THREADING_SINGLE_THREADED)==0&&a.get()==BLAS_THREADING_SINGLE_THREADED){}
 ~ThreadMode(){a.set(old);}
};
struct Stats {std::uint64_t attempted=0,transformed=0,accepted=0,fallback=0,gemms=0;};
inline thread_local Stats stats;
}
