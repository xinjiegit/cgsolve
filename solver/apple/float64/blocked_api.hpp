#pragma once
#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#include <dlfcn.h>
#include <bit>
#include <atomic>
#include <cstdio>
#include <cstring>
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
  gemm=reinterpret_cast<decltype(gemm)>(dlsym(h,"cblas_sgemm$NEWLAPACK"));
  static_assert(sizeof(int)==4);
  auto*oh=dlopen(cg_openblas_path(),RTLD_NOW|RTLD_LOCAL);
  if(oh){
   dgemm=reinterpret_cast<decltype(dgemm)>(dlsym(oh,"scipy_cblas_dgemm"));
   double_threads=reinterpret_cast<decltype(double_threads)>(dlsym(oh,"scipy_openblas_get_num_threads"));
   double_config=reinterpret_cast<decltype(double_config)>(dlsym(oh,"scipy_openblas_get_config"));
  }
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
 bool valid()const noexcept{return gemm&&set&&get;}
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
