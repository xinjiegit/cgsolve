// Common-prefix victim strips; original gate formulas and tile ownership.
#ifndef CG_COMPOSITION_STRIPS
#define CG_COMPOSITION_STRIPS 0
#endif
#ifndef CG_COMPOSITION_STRIP_ROWS
#define CG_COMPOSITION_STRIP_ROWS 512
#endif
#ifndef CG_COMPOSITION_STRIP_MIN_N
#define CG_COMPOSITION_STRIP_MIN_N 4096
#endif
static_assert(CG_COMPOSITION_STRIPS==0 || CG_COMPOSITION_STRIPS==1);
static_assert(CG_COMPOSITION_STRIP_ROWS>=16 && CG_COMPOSITION_STRIP_ROWS%16==0);
static_assert(CG_COMPOSITION_STRIP_MIN_N>=1);
// Private packed-replay pointer-hoisting experiment. External input alias
// contracts are unchanged; restrict applies only to separate internal buffers.
#ifndef CG_HOISTED_REPLAY
#define CG_HOISTED_REPLAY 1
#endif
static_assert(CG_HOISTED_REPLAY==0 || CG_HOISTED_REPLAY==1);
// Extended-thread research epoch:1..64 participants, original general-only arithmetic.
// Linux rebenchmark derivative: GENERAL CSG ONLY.
// The Frank recognizer, adjacent-difference reformulation and forward solve
// are physically absent. These sources always execute the original general
// path, with legitimate exactly-zero/upper-triangular skips retained.
#ifndef CG_REBENCH_PROFILE
#define CG_REBENCH_PROFILE 0
#endif
#ifndef CG_PATH_AUDIT
#define CG_PATH_AUDIT 0
#endif
static_assert(CG_REBENCH_PROFILE==0 || CG_REBENCH_PROFILE==1);
static_assert(CG_PATH_AUDIT==0 || CG_PATH_AUDIT==1);
// Optional terminal cost gate. Default CG_BS_BLOCK=0 retains the base path.
#ifndef CG_BS_ADAPTIVE_MIN_N
#define CG_BS_ADAPTIVE_MIN_N 4096
#endif
#ifndef CG_BS_ADAPTIVE_DENSITY_DEN
#define CG_BS_ADAPTIVE_DENSITY_DEN 8
#endif
static_assert(CG_BS_ADAPTIVE_MIN_N>=1);
static_assert(CG_BS_ADAPTIVE_DENSITY_DEN>=1);
// Copy only coefficient rows that the ordinary replay can actually read.
#ifndef CG_PACK_SUFFIX_ONLY
#define CG_PACK_SUFFIX_ONLY 0
#endif
#ifndef CG_PACK_SUFFIX_AUDIT
#define CG_PACK_SUFFIX_AUDIT 0
#endif
static_assert(CG_PACK_SUFFIX_ONLY==0 || CG_PACK_SUFFIX_ONLY==1);
static_assert(CG_PACK_SUFFIX_AUDIT==0 || CG_PACK_SUFFIX_AUDIT==1);
#ifndef CG_BS_BLOCK
#define CG_BS_BLOCK 0
#endif
#ifndef CG_BS_BLOCK_ROWS
#define CG_BS_BLOCK_ROWS 256
#endif
#ifndef CG_BS_BLOCK_MIN_ROWS
#define CG_BS_BLOCK_MIN_ROWS 512
#endif
static_assert(CG_BS_BLOCK>=0 && CG_BS_BLOCK<=3);
static_assert(CG_BS_BLOCK_ROWS>=16 && CG_BS_BLOCK_ROWS%16==0);
#ifndef CG_COMBO_PANEL
#define CG_COMBO_PANEL 16
#endif
#ifndef CG_COMBO_MIN_N
#define CG_COMBO_MIN_N 4096
#endif
static_assert(CG_COMBO_PANEL==16 || CG_COMBO_PANEL==32 || CG_COMBO_PANEL==64);
#include <cstddef>
#include <cstring>
#ifndef CG_PREPARATION_PACK32
#define CG_PREPARATION_PACK32 0
#endif
static_assert(CG_PREPARATION_PACK32>=0 && CG_PREPARATION_PACK32<=3);
#ifndef CG_PARALLEL_PREPARATION
#define CG_PARALLEL_PREPARATION 0
#endif
#ifndef CG_PREPARATION_ROWS
#define CG_PREPARATION_ROWS 256
#endif
static_assert(CG_PREPARATION_ROWS>=16 && CG_PREPARATION_ROWS%16==0);
// Isolated second-cycle microarchitecture candidates. Defaults retain v13.
#ifndef CG_MICRO_ENCODE
#define CG_MICRO_ENCODE 0
#endif
#ifndef CG_MICRO_MAINT_BITS
#define CG_MICRO_MAINT_BITS 0
#endif
#ifndef CG_MICRO_RHS_CACHE
#define CG_MICRO_RHS_CACHE 0
#endif
static_assert(CG_MICRO_ENCODE==0 || CG_MICRO_ENCODE==1);
static_assert(CG_MICRO_MAINT_BITS==0 || CG_MICRO_MAINT_BITS==1);
static_assert(CG_MICRO_RHS_CACHE==0 || CG_MICRO_RHS_CACHE==1);
// Independent input-phase scheduling proposal; all-off retains core_combo.
#ifndef CG_PARALLEL_SCORE
#define CG_PARALLEL_SCORE 0
#endif
#ifndef CG_PARALLEL_IMPORT
#define CG_PARALLEL_IMPORT 0
#endif
static_assert(CG_PARALLEL_SCORE==0 || CG_PARALLEL_SCORE==1);
static_assert(CG_PARALLEL_IMPORT==0 || CG_PARALLEL_IMPORT==1);
#ifndef CG_COMBO_PANEL
#define CG_COMBO_PANEL 16
#endif
#ifndef CG_COMBO_MIN_N
#define CG_COMBO_MIN_N 4096
#endif
static_assert(CG_COMBO_PANEL==16 || CG_COMBO_PANEL==32 || CG_COMBO_PANEL==64);
#include <cstddef>
#include <cstring>
#ifndef CG_PREPARATION_PACK32
#define CG_PREPARATION_PACK32 0
#endif
static_assert(CG_PREPARATION_PACK32>=0 && CG_PREPARATION_PACK32<=3);
#ifndef CG_PARALLEL_PREPARATION
#define CG_PARALLEL_PREPARATION 0
#endif
#ifndef CG_PREPARATION_ROWS
#define CG_PREPARATION_ROWS 256
#endif
static_assert(CG_PREPARATION_ROWS>=16 && CG_PREPARATION_ROWS%16==0);
// Isolated second-cycle microarchitecture candidates. Defaults retain v13.
#ifndef CG_MICRO_ENCODE
#define CG_MICRO_ENCODE 0
#endif
#ifndef CG_MICRO_MAINT_BITS
#define CG_MICRO_MAINT_BITS 0
#endif
#ifndef CG_MICRO_RHS_CACHE
#define CG_MICRO_RHS_CACHE 0
#endif
static_assert(CG_MICRO_ENCODE==0 || CG_MICRO_ENCODE==1);
static_assert(CG_MICRO_MAINT_BITS==0 || CG_MICRO_MAINT_BITS==1);
static_assert(CG_MICRO_RHS_CACHE==0 || CG_MICRO_RHS_CACHE==1);
#ifndef CG_BACKSOLVE
#define CG_BACKSOLVE 0
#endif
#ifndef CG_BS_PACK
#define CG_BS_PACK 1
#endif
#ifndef CG_BS_VECTOR
#define CG_BS_VECTOR 256
#endif
static_assert(CG_BACKSOLVE==0 || CG_BACKSOLVE==1);
static_assert(CG_BS_PACK==0 || CG_BS_PACK==1);
static_assert(CG_BS_VECTOR==0 || CG_BS_VECTOR==256 || CG_BS_VECTOR==512);
static_assert(!CG_BACKSOLVE || CG_BS_PACK || CG_BS_VECTOR==0,
              "vector substitution requires contiguous slab packing");
static_assert(!CG_BS_BLOCK || (CG_BACKSOLVE && CG_BS_PACK),"blocked terminal solve requires production slab buffers");
#ifndef CG_METADATA
#define CG_METADATA 0
#endif
static_assert(CG_METADATA >= 0 && CG_METADATA <= 2);
#ifndef CG_DIAG
#define CG_DIAG 0
#endif
#ifndef CG_PACKED
#define CG_PACKED 0
#endif
#ifndef CG_RECRUIT
#define CG_RECRUIT 0
#endif
#ifndef CG_INLINE
#define CG_INLINE 0
#endif
#if CG_INLINE
#define CG_ALWAYS_INLINE __attribute__((always_inline)) inline
#else
#define CG_ALWAYS_INLINE
#endif
#include <cstdlib>
#include <memory>
#include <limits>
#ifndef CG_ALIGN
#define CG_ALIGN 0
#endif
template<class T>struct CGAlignedAllocator{
  using value_type=T;template<class U>struct rebind{using other=CGAlignedAllocator<U>;};
  CGAlignedAllocator() noexcept=default;template<class U>CGAlignedAllocator(const CGAlignedAllocator<U>&) noexcept{}
  T* allocate(std::size_t n){if(n>std::numeric_limits<std::size_t>::max()/sizeof(T))throw std::bad_array_new_length();void*p=nullptr;if(posix_memalign(&p,64,n*sizeof(T)))throw std::bad_alloc();return static_cast<T*>(p);}
  void deallocate(T*p,std::size_t)noexcept{std::free(p);}
  template<class U>bool operator==(const CGAlignedAllocator<U>&)const noexcept{return true;}
  template<class U>bool operator!=(const CGAlignedAllocator<U>&)const noexcept{return false;}
};
#ifndef CG_PERSIST
#define CG_PERSIST 0
#endif
#include <sched.h>
#include <cstdlib>
#ifndef CG_PIN
#define CG_PIN 0
#endif
static void cg_pin(int slot,cpu_set_t* previous=nullptr){
  if constexpr(CG_PIN){cpu_set_t old,target;if(sched_getaffinity(0,sizeof(old),&old))std::abort();int found=-1;for(int i=0;i<CPU_SETSIZE;++i)if(CPU_ISSET(i,&old)&&slot--==0){found=i;break;}if(found<0)std::abort();CPU_ZERO(&target);CPU_SET(found,&target);if(sched_setaffinity(0,sizeof(target),&target))std::abort();if(previous)*previous=old;}
}
struct CGCallerPin{cpu_set_t previous;explicit CGCallerPin(int slot){cg_pin(slot,&previous);}~CGCallerPin(){if constexpr(CG_PIN)if(sched_setaffinity(0,sizeof(previous),&previous))std::abort();}};
#ifndef CG_SCORE
#define CG_SCORE 0
#endif
#ifndef CG_PACK
#define CG_PACK 0
#endif
#ifndef CG_SCAN
#define CG_SCAN 0
#endif
#ifndef CG_CACHE
#define CG_CACHE 0
#endif
#ifndef CG_GANG
#define CG_GANG 0
#endif
#ifndef CG_CTHREADS
#define CG_CTHREADS 1
#endif
#ifndef CG_WIDE
#define CG_WIDE 0
#endif
#ifndef CG_PANEL
#define CG_PANEL 0
#endif
// Campaign knobs; defaults reproduce the saved scalar bundle.
#include <chrono>
#include <cstdio>
#ifndef CG_PROFILE
#define CG_PROFILE 0
#endif
#ifndef CG_COLUMN
#define CG_COLUMN 0
#endif
#ifndef CG_HELP
#define CG_HELP 0
#endif
#ifndef CG_R32
#define CG_R32 4
#endif
#ifndef CG_R64
#define CG_R64 2
#endif
#ifndef CG_VICTIMS
#define CG_VICTIMS 1
#endif
#ifndef CG_PREP
#define CG_PREP 0
#endif
// Independent scheduling research: 0 baseline, 1 early retire, 2 shared DAG.
#ifndef CG_SCHEDULE
#define CG_SCHEDULE 0
#endif
#ifndef CG_SCHED_ROWS
#define CG_SCHED_ROWS 64
#endif
#ifndef CG_SCHED_RESERVED
#define CG_SCHED_RESERVED 4
#endif
static_assert(CG_SCHEDULE>=0 && CG_SCHEDULE<=2);
static_assert(CG_SCHED_ROWS>=16 && CG_SCHED_ROWS%16==0);
static_assert(CG_SCHED_RESERVED>=1 && CG_SCHED_RESERVED<=64);
static_assert(CG_SCHEDULE!=2 || (CG_COLUMN && !CG_GANG && !CG_WIDE),
              "shared DAG requires the scalar-column production generator");
static double cg_now(){if constexpr(CG_PROFILE) return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); else return 0;}
// Independent reconstruction from Stable_and_fast_QR.pdf, Listings 1--6.
// Linux backend: tiled matrix and OpenMP column replay. No author source used.
#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <limits>
#include <numeric>
#include <type_traits>
#include <vector>
#include <omp.h>
#include <immintrin.h>
#include <atomic>
#include <thread>
#include <mutex>
#include <condition_variable>
#include <memory>

template<class T> struct Pair { T h, l; };
template<class T> inline Pair<T> neg(Pair<T> z) { return {-z.h,-z.l}; }
template<class T> inline Pair<T> fastsum(T a,T b) {
  T s=a+b, big=std::abs(a)>=std::abs(b)?a:b, small=std::abs(a)>=std::abs(b)?b:a;
  T z=s-big; return {s,small-z};
}
template<class T> inline Pair<T> product(T a,T b) {
  T p=a*b; return {p,std::fma(a,b,-p)};
}
template<class T> inline Pair<T> correct(T a,Pair<T> w,Pair<T> v,bool deferred=false) {
  auto p=product(a,w.h), s=fastsum(v.h,p.h);
  T tail=std::fma(a,w.l,v.l), q=p.l+s.l, c=q+tail;
  return deferred?Pair<T>{s.h,c}:fastsum(s.h,c);
}
template<class T> inline Pair<T> addproduct(T a,T w,Pair<T> v) {
  auto p=product(a,w), s=fastsum(v.h,p.h);
  T q=p.l+s.l, c=q+v.l; return fastsum(s.h,c);
}
template<class T> inline T cq(Pair<T> a,Pair<T> z) {
  T q=z.h/a.h, r=std::fma(-q,a.h,z.h), t=std::fma(-q,a.l,z.l);
  T s=r+t, dq=s/a.h; return q+dq;
}
template<class T> using UInt=std::conditional_t<sizeof(T)==4,uint32_t,uint64_t>;

// Correctly rounded power-of-two reencoding, including subnormal boundaries.
// Integer operations only; preserves zero signs. Numerical exactness is separate.
template<class T> inline T encode(T x,int shift) {
  // Pure identity: avoid bit decoding on the overwhelmingly common zero shift.
  if constexpr(CG_MICRO_ENCODE) if(!shift) return x;
  using U=UInt<T>;
  constexpr int p=std::numeric_limits<T>::digits, bits=sizeof(T)*8;
  constexpr int eb=bits-p, bias=(1<<(eb-1))-1, emin=1-bias, emax=bias;
  constexpr U hidden=U(1)<<(p-1), mask=hidden-1;
  U raw=std::bit_cast<U>(x), sign=raw&(U(1)<<(bits-1));
  int field=int((raw>>(p-1))&((U(1)<<eb)-1));
  U frac=raw&mask;
  if (field==((1<<eb)-1)||(!field&&!frac)||!shift) return x;
  if constexpr(CG_MICRO_ENCODE) {
    // Normal-to-normal exact dyadic scaling only changes the exponent field.
    // Widen before addition so this classifier introduces no signed-int overflow.
    if(field) {
      const int64_t next=int64_t(field)+int64_t(shift);
      if(next>0 && next<((int64_t(1)<<eb)-1))
        return std::bit_cast<T>(sign|(U(next)<<(p-1))|frac);
    }
  }
  // The original normalization, subnormal ties-to-even and overflow path.
  U sig=field?(hidden|frac):frac;
  int base=(field?field-bias:emin)-(p-1)+shift;
  int length=bits-std::countl_zero(sig), e=base+length-1;
  if(e>emax) return std::bit_cast<T>(sign|(((U(1)<<eb)-1)<<(p-1)));
  if(e>=emin) {
    U normal=sig<<(p-length);
    return std::bit_cast<T>(sign|(U(e+bias)<<(p-1))|(normal&mask));
  }
  int right=emin-(p-1)-base;
  U sub=0;
  if(right<=0) sub=sig<<(-right);
  else if(right<bits) {
    sub=sig>>right;
    U remainder=sig&((U(1)<<right)-1), half=U(1)<<(right-1);
    if(remainder>half||(remainder==half&&(sub&1))) ++sub;
  }
  return std::bit_cast<T>(sign|sub);
}
template<class T> inline Pair<T> encode(Pair<T> z,int k) {
  return {encode(z.h,k),encode(z.l,k)};
}
template<class T> struct Rotation { T a=0,b=0; int form=0,st=0,sb=0; };
struct Stats { uint64_t active=0,exchange=0,maintenance=0,haar=0; int shift=0,kind=0; };


// Audit flags: 8 no Haar, 16 no RHS compensation, 32 no diagonal
// compensation, 64 ordinary terminal solve, 256 ordinary coefficient quotients.
// Existing flags: 1 general-only, 2 plain structural, 4 disable column sorting.
static bool audit_parking=false;
static int coefficient_count(int n,int t) { return CG_SCHEDULE==2?std::min(n,t):std::min(n,std::min(t,CG_GANG?t:CG_CTHREADS)); }
static int replay_count(int n,int t) { return (CG_GANG||CG_SCHEDULE==2)?1:std::min(n,t-coefficient_count(n,t)+1); }
class TaskTeam {
  int size_;
  const bool parking=audit_parking;
  std::vector<std::thread> workers;
  std::unique_ptr<std::atomic<uint64_t>[]> completed;
  std::atomic<uint64_t> epoch{0};
  std::atomic<bool> stop{false},batch{false};
  std::mutex mutex;
  std::condition_variable cv;
  void (*callback)(void*,int)=nullptr;
  void* context=nullptr;
public:
  explicit TaskTeam(int size,int offset=0):size_(size),completed(new std::atomic<uint64_t>[size-1]) {
    for(int i=0;i<size-1;++i) completed[i].store(0);
    try { for(int id=0;id<size-1;++id) workers.emplace_back([this,id,offset] {
      cg_pin(offset+id);
      uint64_t seen=0;
      while(!stop.load(std::memory_order_acquire)) {
        uint64_t current=epoch.load(std::memory_order_acquire);
        if(current==seen) {
          if(batch.load(std::memory_order_relaxed)&&!parking) _mm_pause();
          else {
            std::unique_lock<std::mutex> lock(mutex);
            cv.wait(lock,[&] { return stop.load()||(!parking&&batch.load())||epoch.load()!=seen; });
          }
          continue;
        }
        callback(context,id);
        if(parking) {
          { std::lock_guard<std::mutex> lock(mutex); completed[id].store(current,std::memory_order_release); }
          cv.notify_all();
        } else completed[id].store(current,std::memory_order_release);
        seen=current;
      }
    }); } catch(...) {
      stop.store(true,std::memory_order_release); cv.notify_all();
      for(auto& thread:workers) thread.join(); throw;
    }
  }
  size_t dynamic_bytes() const {
    return workers.capacity()*sizeof(std::thread)+size_t(size_-1)*sizeof(std::atomic<uint64_t>);
  }
  ~TaskTeam() {
    { std::lock_guard<std::mutex> lock(mutex); stop.store(true,std::memory_order_release); }
    cv.notify_all();
    for(auto& thread:workers) thread.join();
  }
  int size() const { return size_; }
  void active(bool value) {
    { std::lock_guard<std::mutex> lock(mutex); batch.store(value,std::memory_order_release); }
    cv.notify_all();
  }
  void start(void (*fn)(void*,int),void* ctx) {
    { std::lock_guard<std::mutex> lock(mutex);
      callback=fn; context=ctx; epoch.fetch_add(1,std::memory_order_release); }
    cv.notify_all();
  }
  void join() {
    uint64_t wanted=epoch.load(std::memory_order_acquire);
    if(parking) {
      std::unique_lock<std::mutex> lock(mutex);
      cv.wait(lock,[&] { for(int i=0;i<size_-1;++i) if(completed[i].load(std::memory_order_acquire)!=wanted) return false; return true; });
    } else for(int i=0;i<size_-1;++i)
      while(completed[i].load(std::memory_order_acquire)!=wanted) _mm_pause();
  }
  void run(void (*fn)(void*,int),void* ctx) {
    start(fn,ctx); fn(ctx,size_-1); join();
  }
};

template<class T> struct LaneOps;
template<> struct LaneOps<float> {
 using V=__m256; static constexpr int count=32/sizeof(float);
 static V load(const float*p){return _mm256_loadu_ps(p);}
 static void store(float*p,V x){_mm256_storeu_ps(p,x);}
 static V set(float x){return _mm256_set1_ps(x);}
 static V add(V a,V b){return _mm256_add_ps(a,b);}
 static V sub(V a,V b){return _mm256_sub_ps(a,b);}
 static V mul(V a,V b){return _mm256_mul_ps(a,b);}
 static V div(V a,V b){return _mm256_div_ps(a,b);}
 static V fma(V a,V b,V c){return _mm256_fmadd_ps(a,b,c);}
 static V neg(V a){return _mm256_xor_ps(a,set(-0.0));}
 static V abs(V a){return _mm256_andnot_ps(set(-0.0),a);}
 static V ge(V a,V b){return _mm256_cmp_ps(a,b,_CMP_GE_OQ);}
 static V ne(V a,V b){return _mm256_cmp_ps(a,b,_CMP_NEQ_OQ);}
 static V and_(V a,V b){return _mm256_and_ps(a,b);}
 static V select(V m,V a,V b){return _mm256_blendv_ps(b,a,m);}
 static int mask(V a){return _mm256_movemask_ps(a);}
};
template<> struct LaneOps<double> {
 using V=__m256d; static constexpr int count=32/sizeof(double);
 static V load(const double*p){return _mm256_loadu_pd(p);}
 static void store(double*p,V x){_mm256_storeu_pd(p,x);}
 static V set(double x){return _mm256_set1_pd(x);}
 static V add(V a,V b){return _mm256_add_pd(a,b);}
 static V sub(V a,V b){return _mm256_sub_pd(a,b);}
 static V mul(V a,V b){return _mm256_mul_pd(a,b);}
 static V div(V a,V b){return _mm256_div_pd(a,b);}
 static V fma(V a,V b,V c){return _mm256_fmadd_pd(a,b,c);}
 static V neg(V a){return _mm256_xor_pd(a,set(-0.0));}
 static V abs(V a){return _mm256_andnot_pd(set(-0.0),a);}
 static V ge(V a,V b){return _mm256_cmp_pd(a,b,_CMP_GE_OQ);}
 static V ne(V a,V b){return _mm256_cmp_pd(a,b,_CMP_NEQ_OQ);}
 static V and_(V a,V b){return _mm256_and_pd(a,b);}
 static V select(V m,V a,V b){return _mm256_blendv_pd(b,a,m);}
 static int mask(V a){return _mm256_movemask_pd(a);}
};
template<class T,int Bits> struct CGBacksolveOps;
template<> struct CGBacksolveOps<float,256> {
  using V=__m256;using M=__m256;
  static constexpr int width=8, all=(1<<width)-1;
  static V load(const float*p){return _mm256_loadu_ps(p);}
  static V set(float x){return _mm256_set1_ps(x);}
  static V add(V a,V b){return _mm256_add_ps(a,b);}
  static V sub(V a,V b){return _mm256_sub_ps(a,b);}
  static V mul(V a,V b){return _mm256_mul_ps(a,b);}
  static V fma(V a,V b,V c){return _mm256_fmadd_ps(a,b,c);}
  static V neg(V x){return _mm256_xor_ps(x,set(-0.0f));}
  static V abs(V x){return _mm256_andnot_ps(set(-0.0f),x);}
  static M and_(M a,M b){return _mm256_and_ps(a,b);}
  static M ge(V a,V b){return _mm256_cmp_ps(a,b,_CMP_GE_OQ);}
  static M finite(V x){return _mm256_cmp_ps(abs(x),set(std::numeric_limits<float>::max()),_CMP_LE_OQ);}
  static M nonzero(V x){return _mm256_cmp_ps(x,set(0),_CMP_NEQ_UQ);}
  static V select(M m,V a,V b){return _mm256_blendv_ps(b,a,m);}
  static int bits(M m){return _mm256_movemask_ps(m);}
  static void store_mask(float*p,V old,V x,M m){_mm256_storeu_ps(p,_mm256_blendv_ps(old,x,m));}
};
template<> struct CGBacksolveOps<float,512> {
  using V=__m512;using M=__mmask16;
  static constexpr int width=16, all=(1<<width)-1;
  static V load(const float*p){return _mm512_loadu_ps(p);}
  static V set(float x){return _mm512_set1_ps(x);}
  static V add(V a,V b){return _mm512_add_ps(a,b);}
  static V sub(V a,V b){return _mm512_sub_ps(a,b);}
  static V mul(V a,V b){return _mm512_mul_ps(a,b);}
  static V fma(V a,V b,V c){return _mm512_fmadd_ps(a,b,c);}
  static V neg(V x){return _mm512_castsi512_ps(_mm512_xor_si512(_mm512_castps_si512(x),_mm512_castps_si512(set(-0.0f))));}
  static V abs(V x){return _mm512_castsi512_ps(_mm512_andnot_si512(_mm512_castps_si512(set(-0.0f)),_mm512_castps_si512(x)));}
  static M and_(M a,M b){return M(a&b);}
  static M ge(V a,V b){return _mm512_cmp_ps_mask(a,b,_CMP_GE_OQ);}
  static M finite(V x){return _mm512_cmp_ps_mask(abs(x),set(std::numeric_limits<float>::max()),_CMP_LE_OQ);}
  static M nonzero(V x){return _mm512_cmp_ps_mask(x,set(0),_CMP_NEQ_UQ);}
  static V select(M m,V a,V b){return _mm512_mask_blend_ps(m,b,a);}
  static int bits(M m){return int(m);}
  static void store_mask(float*p,V old,V x,M m){(void)old;_mm512_mask_storeu_ps(p,m,x);}
};
template<> struct CGBacksolveOps<double,256> {
  using V=__m256d;using M=__m256d;
  static constexpr int width=4, all=(1<<width)-1;
  static V load(const double*p){return _mm256_loadu_pd(p);}
  static V set(double x){return _mm256_set1_pd(x);}
  static V add(V a,V b){return _mm256_add_pd(a,b);}
  static V sub(V a,V b){return _mm256_sub_pd(a,b);}
  static V mul(V a,V b){return _mm256_mul_pd(a,b);}
  static V fma(V a,V b,V c){return _mm256_fmadd_pd(a,b,c);}
  static V neg(V x){return _mm256_xor_pd(x,set(-0.0));}
  static V abs(V x){return _mm256_andnot_pd(set(-0.0),x);}
  static M and_(M a,M b){return _mm256_and_pd(a,b);}
  static M ge(V a,V b){return _mm256_cmp_pd(a,b,_CMP_GE_OQ);}
  static M finite(V x){return _mm256_cmp_pd(abs(x),set(std::numeric_limits<double>::max()),_CMP_LE_OQ);}
  static M nonzero(V x){return _mm256_cmp_pd(x,set(0),_CMP_NEQ_UQ);}
  static V select(M m,V a,V b){return _mm256_blendv_pd(b,a,m);}
  static int bits(M m){return _mm256_movemask_pd(m);}
  static void store_mask(double*p,V old,V x,M m){_mm256_storeu_pd(p,_mm256_blendv_pd(old,x,m));}
};
template<> struct CGBacksolveOps<double,512> {
  using V=__m512d;using M=__mmask8;
  static constexpr int width=8, all=(1<<width)-1;
  static V load(const double*p){return _mm512_loadu_pd(p);}
  static V set(double x){return _mm512_set1_pd(x);}
  static V add(V a,V b){return _mm512_add_pd(a,b);}
  static V sub(V a,V b){return _mm512_sub_pd(a,b);}
  static V mul(V a,V b){return _mm512_mul_pd(a,b);}
  static V fma(V a,V b,V c){return _mm512_fmadd_pd(a,b,c);}
  static V neg(V x){return _mm512_castsi512_pd(_mm512_xor_si512(_mm512_castpd_si512(x),_mm512_castpd_si512(set(-0.0))));}
  static V abs(V x){return _mm512_castsi512_pd(_mm512_andnot_si512(_mm512_castpd_si512(set(-0.0)),_mm512_castpd_si512(x)));}
  static M and_(M a,M b){return M(a&b);}
  static M ge(V a,V b){return _mm512_cmp_pd_mask(a,b,_CMP_GE_OQ);}
  static M finite(V x){return _mm512_cmp_pd_mask(abs(x),set(std::numeric_limits<double>::max()),_CMP_LE_OQ);}
  static M nonzero(V x){return _mm512_cmp_pd_mask(x,set(0),_CMP_NEQ_UQ);}
  static V select(M m,V a,V b){return _mm512_mask_blend_pd(m,b,a);}
  static int bits(M m){return int(m);}
  static void store_mask(double*p,V old,V x,M m){(void)old;_mm512_mask_storeu_pd(p,m,x);}
};

static double csg_rebench_now() {
  if constexpr(CG_REBENCH_PROFILE)
    return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
  else return 0;
}

template<class T> struct Workspace {
  // Stage bits prove execution in a separate untimed audit build.
  // 1 entered,2 finite/scale scan,4 permutation,8 import,16 reset,
  // 32 optional preparation complete,64 reduction complete,128 accepted x.
  uint64_t rebench_stage=0;
  double rebench_seconds[8]={};
  void rebench_mark(uint64_t bit) { if constexpr(CG_PATH_AUDIT) rebench_stage|=bit; }

  int n,panel,threads=8,flags=0,kind=0;
  std::vector<T,std::conditional_t<CG_ALIGN,CGAlignedAllocator<T>,std::allocator<T>>> matrix;
  std::vector<T> low,weight,score,packed;
  std::vector<T> bs_high,bs_low,bs_slab;
  std::vector<Pair<T>> rhs;
  std::vector<int> order,plain_begin;
  std::vector<std::vector<int>> mixed_rows;
  // After the previous replay joins, each complete group records:
  // [group first+R, dense_end): every row has an active gate;
  // [dense_end, prefix_end): compact mixed_rows contains exactly active rows;
  // [prefix_end, n): every gate is ordinary, without maintenance.
  std::vector<int> mixed_dense_end,mixed_prefix_end;
  std::vector<Rotation<T>> records,spare_records;
  TaskTeam coefficient_team,replay_team;
  struct alignas(64) Progress { std::atomic<int> value{-1}; };
  std::unique_ptr<Progress[]> progress;
  struct alignas(64) SharedColumn {
    std::atomic<int> next_row{0}; // n+1 denotes a finalized column.
    std::atomic<bool> owned{false};
  };
  std::unique_ptr<SharedColumn[]> shared_columns;
  std::atomic<int> stage_error{0};
  struct alignas(128) Counters { Stats value; };
  Counters counters[64];
  Stats stats;
  explicit Workspace(int nn,int pp,int tt=8):n(nn),panel(std::min(nn,pp)),threads(tt),
    matrix(size_t(nn+1)*((nn+15)/16)*16),low(nn),weight(nn),score(nn),packed(CG_PACKED?size_t(2)*nn*std::min(nn,pp):0),
    bs_high(CG_BACKSOLVE?nn:0),bs_low(CG_BACKSOLVE?nn:0),
    bs_slab(CG_BACKSOLVE&&CG_BS_PACK?size_t(16)*nn:0),rhs(nn),
    order(nn),plain_begin(nn),mixed_rows(std::min(nn,pp)),
    mixed_dense_end(CG_METADATA?std::min(nn,pp):0),mixed_prefix_end(CG_METADATA?std::min(nn,pp):0),
    records(size_t(nn)*std::min(nn,pp)),
    spare_records(size_t(nn)*std::min(nn,pp)),coefficient_team(coefficient_count(nn,tt)),
    replay_team(replay_count(nn,tt),coefficient_count(nn,tt)),progress(new Progress[nn]),shared_columns(CG_SCHEDULE==2?new SharedColumn[std::min(nn,pp)]:nullptr) { if constexpr(!CG_METADATA) for(auto& rows:mixed_rows) rows.reserve(nn); }
  int rebench_storage_ranges(uintptr_t* addresses,size_t* sizes,int count) const {
    if(!addresses||!sizes||count<8) return -1;
    int index=0;
    auto store=[&](const void* data,size_t bytes) {
      addresses[index]=bytes?reinterpret_cast<uintptr_t>(data):uintptr_t(0);
      sizes[index]=bytes; ++index;
    };
    store(matrix.data(),matrix.capacity()*sizeof(T));
    store(rhs.data(),rhs.capacity()*sizeof(Pair<T>));
    store(weight.data(),weight.capacity()*sizeof(T));
    store(low.data(),low.capacity()*sizeof(T));
    store(score.data(),score.capacity()*sizeof(T));
    store(records.data(),records.capacity()*sizeof(Rotation<T>));
    store(packed.data(),packed.capacity()*sizeof(T));
    store(bs_slab.data(),bs_slab.capacity()*sizeof(T));
    return index;
  }
  size_t bytes() const {
    size_t compact=mixed_rows.capacity()*sizeof(std::vector<int>);
    for(const auto& rows:mixed_rows) compact+=rows.capacity()*sizeof(int);
    return compact+sizeof(*this)+(matrix.capacity()+low.capacity()+weight.capacity()+score.capacity()+packed.capacity()+bs_high.capacity()+bs_low.capacity()+bs_slab.capacity())*sizeof(T)
      +rhs.capacity()*sizeof(Pair<T>)+(order.capacity()+plain_begin.capacity()+mixed_dense_end.capacity()+mixed_prefix_end.capacity())*sizeof(int)
      +(records.capacity()+spare_records.capacity())*sizeof(Rotation<T>)+size_t(n)*sizeof(Progress)
      +coefficient_team.dynamic_bytes()+replay_team.dynamic_bytes()+(CG_SCHEDULE==2?size_t(panel)*sizeof(SharedColumn):0);
  }
  T* row(int i,int col) { return matrix.data()+size_t(col/16)*(n+1)*16+size_t(i)*16+col%16; }
  T& at(int i,int col) { return *row(i,col); }
  int maintain(T& f,Stats& count) {
    constexpr int bound=sizeof(T)==4?62:510;
    if constexpr(CG_MICRO_MAINT_BITS) {
      using U=UInt<T>;
      constexpr int p=std::numeric_limits<T>::digits,bits=sizeof(T)*8;
      constexpr int eb=bits-p,bias=(1<<(eb-1))-1;
      constexpr U first=U(bound+bias)<<(p-1);
      constexpr U second=U(2*bound+bias)<<(p-1);
      constexpr U infinity=((U(1)<<eb)-1)<<(p-1);
      const U raw=std::bit_cast<U>(f);
      // Unsigned positive IEEE ordering is numerical ordering. The interval
      // also excludes negative values, signed zeros, infinities and all NaNs.
      if(raw>first && raw<infinity) {
        int m=raw<=second?bound:2*bound;
        f=encode(f,-m); ++count.maintenance; return -m/2;
      }
      return 0;
    } else {
      if(std::isfinite(f)&&f>std::ldexp(T(1),bound)) {
        int m=f<=std::ldexp(T(1),2*bound)?bound:2*bound;
        f=encode(f,-m); ++count.maintenance; return -m/2;
      }
      return 0;
    }
  }
  CG_ALWAYS_INLINE Rotation<T> generate(int j,int i,T& ell,Stats& count) {
    T a=at(j,j),z=at(i,j); Rotation<T> r;
    if(z==0) return r;
    ++count.active;
    bool ordinary=a!=0&&std::abs(a)>=std::abs(z);
    Pair<T> pivot;
    T fj,fi;
    if(ordinary) {
      r.form=1; r.b=(flags&256)?z/a:cq(Pair<T>{a,ell},Pair<T>{z,0});
      T ratio=weight[j]/weight[i]; r.a=ratio*r.b;
      T h=std::fma(r.a,r.b,T(1)); fj=weight[j]*h; fi=weight[i]*h;
      pivot=(flags&32)?Pair<T>{std::fma(r.a,z,a),0}:correct(r.a,Pair<T>{z,0},Pair<T>{a,ell});
    } else {
      ++count.exchange; r.form=2; r.b=(flags&256)?a/z:cq(Pair<T>{z,0},Pair<T>{a,ell});
      T ratio=weight[i]/weight[j]; r.a=ratio*r.b;
      T h=std::fma(r.a,r.b,T(1)); fj=weight[i]*h; fi=weight[j]*h;
      pivot=(flags&32)?Pair<T>{std::fma(r.a,a,z),0}:correct(r.a,Pair<T>{a,ell},Pair<T>{z,0});
    }
    r.st=maintain(fj,count); r.sb=maintain(fi,count); weight[j]=fj; weight[i]=fi;
    at(j,j)=pivot.h; ell=pivot.l; at(i,j)=0; return r;
  }
  // Cached pivot high/low/weight belong only to this coefficient column.
  // Predecessor publication completes its one victim update to row j;
  // successor columns never read this smaller pivot index as a victim.
  CG_ALWAYS_INLINE Rotation<T> generate_cached(T& a,T& ell,T z,T& wj,T& wi,Stats& count) {
    Rotation<T> r;
    if(z==0) return r;
    ++count.active;
    bool ordinary=a!=0&&std::abs(a)>=std::abs(z);
    Pair<T> pivot;
    T fj,fi;
    if(ordinary) {
      r.form=1; r.b=(flags&256)?z/a:cq(Pair<T>{a,ell},Pair<T>{z,0});
      T ratio=wj/wi; r.a=ratio*r.b;
      T h=std::fma(r.a,r.b,T(1)); fj=wj*h; fi=wi*h;
      pivot=(flags&32)?Pair<T>{std::fma(r.a,z,a),0}:correct(r.a,Pair<T>{z,0},Pair<T>{a,ell});
    } else {
      ++count.exchange; r.form=2; r.b=(flags&256)?a/z:cq(Pair<T>{z,0},Pair<T>{a,ell});
      T ratio=wi/wj; r.a=ratio*r.b;
      T h=std::fma(r.a,r.b,T(1)); fj=wi*h; fi=wj*h;
      pivot=(flags&32)?Pair<T>{std::fma(r.a,a,z),0}:correct(r.a,Pair<T>{a,ell},Pair<T>{z,0});
    }
    r.st=maintain(fj,count); r.sb=maintain(fi,count); wj=fj; wi=fi;
    a=pivot.h; ell=pivot.l; return r;
  }
  CG_ALWAYS_INLINE void diagonal(const Rotation<T>& r,T v,T w,int i,T& top,T& bottom) {
    if(flags&32) {
      if(r.form==1) { top=std::fma(r.a,w,v); bottom=std::fma(-r.b,v,w); }
      else { top=std::fma(r.a,v,w); bottom=std::fma(r.b,w,-v); }
      low[i]=0; return;
    }
    Pair<T> a{v,0}, b{w,low[i]}, x,y;
    if(r.form==1) { x=correct(r.a,b,a); y=correct(-r.b,a,b); }
    else { x=correct(r.a,a,b); y=correct(r.b,b,neg(a)); }
    top=x.h; bottom=y.h; low[i]=y.l;
  }
  void update_slow(const Rotation<T>& r,int j,int i,int first,int last,bool overwritten) {
    if(!r.form) return;

    if constexpr(CG_PANEL) {
      if(!overwritten && last%16==0 && first<last && first>=last-16 && i>=last && !r.st && !r.sb) {
        T* top=row(j,last-16); T* bottom=row(i,last-16); int begin=first-(last-16);
        if constexpr(sizeof(T)==4) {
          __m512 a=_mm512_loadu_ps(top),b=_mm512_loadu_ps(bottom);
          __m512 aa=_mm512_set1_ps(r.a),bb=_mm512_set1_ps(r.b),x,y;
          if(r.form==1){x=_mm512_fmadd_ps(aa,b,a);y=_mm512_fnmadd_ps(bb,a,b);}
          else{x=_mm512_fmadd_ps(aa,a,b);y=_mm512_fmsub_ps(bb,b,a);}
          __mmask16 m=__mmask16(0xffffu<<begin);_mm512_mask_storeu_ps(top,m,x);_mm512_mask_storeu_ps(bottom,m,y);
        } else {
          __m512d aa=_mm512_set1_pd(r.a),bb=_mm512_set1_pd(r.b);
          for(int v=0;v<2;++v){
            __m512d a=_mm512_loadu_pd(top+8*v),b=_mm512_loadu_pd(bottom+8*v),x,y;
            if(r.form==1){x=_mm512_fmadd_pd(aa,b,a);y=_mm512_fnmadd_pd(bb,a,b);}
            else{x=_mm512_fmadd_pd(aa,a,b);y=_mm512_fmsub_pd(bb,b,a);}
            __mmask8 m=begin<=8*v?0xff:begin>=8*(v+1)?0:__mmask8(0xffu<<(begin-8*v));
            _mm512_mask_storeu_pd(top+8*v,m,x);_mm512_mask_storeu_pd(bottom+8*v,m,y);
          }
        }
        return;
      }
    }

    // Scalar gate, vector panel update: preserve inactive earlier columns.
    if constexpr(sizeof(T)==4) {
      if(!overwritten && last%16==0 && first<last && first>=last-16 && i>=last && !r.st && !r.sb) {
        T* top=row(j,last-16); T* bottom=row(i,last-16);
        int begin=first-(last-16);
        const __m128 alpha=_mm_set1_ps(r.a), beta=_mm_set1_ps(r.b);
        for(int k=(begin/4)*4;k<16;k+=4) {
          __m128 a=_mm_loadu_ps(top+k),b=_mm_loadu_ps(bottom+k),x,y;
          if(r.form==1) { x=_mm_fmadd_ps(alpha,b,a); y=_mm_fnmadd_ps(beta,a,b); }
          else { x=_mm_fmadd_ps(alpha,a,b); y=_mm_fmsub_ps(beta,b,a); }
          __m128 mask=_mm_castsi128_ps(_mm_set_epi32(k+3>=begin?-1:0,k+2>=begin?-1:0,k+1>=begin?-1:0,k>=begin?-1:0));
          _mm_storeu_ps(top+k,_mm_blendv_ps(a,x,mask));
          _mm_storeu_ps(bottom+k,_mm_blendv_ps(b,y,mask));
        }
        return;
      }
    }
    bool special=i>=first&&i<last;
    T oldtop=0,oldbottom=0;
    if(special) { oldtop=at(j,i); oldbottom=at(i,i); }
    for(int start=first;start<last;) {
      int end=std::min(last,16*(start/16+1)), count=end-start;
      T* top=row(j,start); T* bottom=row(i,start);
      if(r.form==1) {
        #pragma omp simd
        for(int k=0;k<count;++k) {
          T v=top[k],w=bottom[k]; top[k]=std::fma(r.a,w,v); bottom[k]=std::fma(-r.b,v,w);
        }
      } else {
        #pragma omp simd
        for(int k=0;k<count;++k) {
          T v=top[k],w=bottom[k]; top[k]=std::fma(r.a,v,w); bottom[k]=std::fma(r.b,w,-v);
        }
      }
      start=end;
    }
    if(special) diagonal(r,oldtop,oldbottom,i,at(j,i),at(i,i));
    if(r.st||r.sb) {
      for(int k=first;k<last;++k) {
        at(j,k)=encode(at(j,k),r.st); at(i,k)=encode(at(i,k),r.sb);
      }
      if(special) low[i]=encode(low[i],r.sb);
    }
    (void)overwritten; // This backend evaluates and overwrites the special lane.
  }


  // Keep the common coefficient-panel update visible to the generator.
  // Slow diagonal, maintenance, tail and replay paths retain the original code.
  __attribute__((always_inline)) inline void update(const Rotation<T>& r,int j,int i,int first,int last,bool overwritten){
    if constexpr(CG_INLINE){
      if(!r.form)return;
      if(!overwritten&&last%16==0&&first<last&&first>=last-16&&i>=last&&!r.st&&!r.sb){
        T*top=row(j,last-16);T*bottom=row(i,last-16);int begin=first-(last-16);
        if constexpr(sizeof(T)==4){__m128 aa=_mm_set1_ps(r.a),bb=_mm_set1_ps(r.b);for(int k=(begin/4)*4;k<16;k+=4){__m128 a=_mm_loadu_ps(top+k),b=_mm_loadu_ps(bottom+k),x,y;if(r.form==1){x=_mm_fmadd_ps(aa,b,a);y=_mm_fnmadd_ps(bb,a,b);}else{x=_mm_fmadd_ps(aa,a,b);y=_mm_fmsub_ps(bb,b,a);}__m128 m=_mm_castsi128_ps(_mm_set_epi32(k+3>=begin?-1:0,k+2>=begin?-1:0,k+1>=begin?-1:0,k>=begin?-1:0));_mm_storeu_ps(top+k,_mm_blendv_ps(a,x,m));_mm_storeu_ps(bottom+k,_mm_blendv_ps(b,y,m));}}
        else{__m256d aa=_mm256_set1_pd(r.a),bb=_mm256_set1_pd(r.b);for(int k=(begin/4)*4;k<16;k+=4){__m256d a=_mm256_loadu_pd(top+k),b=_mm256_loadu_pd(bottom+k),x,y;if(r.form==1){x=_mm256_fmadd_pd(aa,b,a);y=_mm256_fnmadd_pd(bb,a,b);}else{x=_mm256_fmadd_pd(aa,a,b);y=_mm256_fmsub_pd(bb,b,a);}__m256d m=_mm256_castsi256_pd(_mm256_set_epi64x(k+3>=begin?-1:0,k+2>=begin?-1:0,k+1>=begin?-1:0,k>=begin?-1:0));_mm256_storeu_pd(top+k,_mm256_blendv_pd(a,x,m));_mm256_storeu_pd(bottom+k,_mm256_blendv_pd(b,y,m));}}
        return;
      }
    }
    update_slow(r,j,i,first,last,overwritten);
  }
  template<int R> void mixed_list_span(int start,int panelbegin,int lo,int hi,int first,int last,const Rotation<T>* rec) {
    const int width=hi-lo;
    const auto& rows=mixed_rows[start-panelbegin];
    auto begin=std::lower_bound(rows.begin(),rows.end(),first);
    auto finish=std::lower_bound(begin,rows.end(),last);
    if(begin==finish) return;
    alignas(64) T carry[R][16];
    for(int r=0;r<R;++r) for(int k=0;k<width;++k) carry[r][k]=at(start+r,lo+k);
    for(auto it=begin;it!=finish;++it) {
      int i=*it;
      alignas(64) T bottom[16];
      for(int k=0;k<width;++k) bottom[k]=at(i,lo+k);
      #pragma GCC unroll 4
      for(int rr=0;rr<R;++rr) {
        const auto& r=rec[size_t(start+rr-panelbegin)*n+i];
        if(!r.form) continue;
        const bool special=i>=lo&&i<hi;
        T oldtop=0,oldbottom=0;
        if(special) { oldtop=carry[rr][i-lo]; oldbottom=bottom[i-lo]; }
        if(r.form==1) {
          #pragma omp simd
          for(int k=0;k<width;++k) {
            T v=carry[rr][k],w=bottom[k];
            carry[rr][k]=std::fma(r.a,w,v); bottom[k]=std::fma(-r.b,v,w);
          }
        } else {
          #pragma omp simd
          for(int k=0;k<width;++k) {
            T v=carry[rr][k],w=bottom[k];
            carry[rr][k]=std::fma(r.a,v,w); bottom[k]=std::fma(r.b,w,-v);
          }
        }
        if(special) diagonal(r,oldtop,oldbottom,i,carry[rr][i-lo],bottom[i-lo]);
        if(r.st||r.sb) {
          for(int k=0;k<width;++k) {
            carry[rr][k]=encode(carry[rr][k],r.st); bottom[k]=encode(bottom[k],r.sb);
          }
          if(special) low[i]=encode(low[i],r.sb);
        }
      }
      for(int k=0;k<width;++k) at(i,lo+k)=bottom[k];
    }
    for(int r=0;r<R;++r) for(int k=0;k<width;++k) at(start+r,lo+k)=carry[r][k];
  }

  template<int R> void mixed_dense_span(int start,int panelbegin,int lo,int hi,int first,int last,const Rotation<T>* rec) {
    if(first>=last) return;
    const int width=hi-lo;
    alignas(64) T carry[R][16];
    for(int r=0;r<R;++r) for(int k=0;k<width;++k) carry[r][k]=at(start+r,lo+k);
    for(int i=first;i<last;++i) {
      alignas(64) T bottom[16];
      for(int k=0;k<width;++k) bottom[k]=at(i,lo+k);
      #pragma GCC unroll 4
      for(int rr=0;rr<R;++rr) {
        const auto& r=rec[size_t(start+rr-panelbegin)*n+i];
        if(!r.form) continue;
        const bool special=i>=lo&&i<hi;
        T oldtop=0,oldbottom=0;
        if(special) { oldtop=carry[rr][i-lo]; oldbottom=bottom[i-lo]; }
        if(r.form==1) {
          #pragma omp simd
          for(int k=0;k<width;++k) {
            T v=carry[rr][k],w=bottom[k];
            carry[rr][k]=std::fma(r.a,w,v); bottom[k]=std::fma(-r.b,v,w);
          }
        } else {
          #pragma omp simd
          for(int k=0;k<width;++k) {
            T v=carry[rr][k],w=bottom[k];
            carry[rr][k]=std::fma(r.a,v,w); bottom[k]=std::fma(r.b,w,-v);
          }
        }
        if(special) diagonal(r,oldtop,oldbottom,i,carry[rr][i-lo],bottom[i-lo]);
        if(r.st||r.sb) {
          for(int k=0;k<width;++k) {
            carry[rr][k]=encode(carry[rr][k],r.st); bottom[k]=encode(bottom[k],r.sb);
          }
          if(special) low[i]=encode(low[i],r.sb);
        }
      }
      for(int k=0;k<width;++k) at(i,lo+k)=bottom[k];
    }
    for(int r=0;r<R;++r) for(int k=0;k<width;++k) at(start+r,lo+k)=carry[r][k];
  }

  template<int R> void mixed_span(int start,int panelbegin,int lo,int hi,int first,int last,const Rotation<T>* rec) {
    if(first>=last) return;
    if constexpr(CG_METADATA) {
      const int group=start-panelbegin;
      const int dense_end=mixed_dense_end[group],prefix_end=mixed_prefix_end[group];
      // With no holes before the ordinary suffix, the whole range is active.
      if(dense_end==prefix_end||last<=dense_end||first>=prefix_end) {
        mixed_dense_span<R>(start,panelbegin,lo,hi,first,last,rec);
        return;
      }
      // Each call commits/reloads identical carry words; splitting introduces
      // no arithmetic and preserves ascending victim and pivot order.
      const int dense_last=std::min(last,dense_end);
      if(first<dense_last) mixed_dense_span<R>(start,panelbegin,lo,hi,first,dense_last,rec);
      const int sparse_first=std::max(first,dense_end),sparse_last=std::min(last,prefix_end);
      if(sparse_first<sparse_last) mixed_list_span<R>(start,panelbegin,lo,hi,sparse_first,sparse_last,rec);
      const int suffix_first=std::max(first,prefix_end);
      if(suffix_first<last) mixed_dense_span<R>(start,panelbegin,lo,hi,suffix_first,last,rec);
    } else mixed_list_span<R>(start,panelbegin,lo,hi,first,last,rec);
  }


  // Diagnostic only: default0 removes every check/load/call at compile time.
  template<int R> __attribute__((always_inline)) inline
  void audit_packed_read(int start,int panelbegin,int i,int rr,const Rotation<T>* rec) {
    if constexpr(CG_PACK_SUFFIX_AUDIT && CG_PACKED) {
      if(start<panelbegin||start<0||start+R>n||start-panelbegin+R>panel||
         i<0||i>=n||rr<0||rr>=R||!rec) {
        std::fprintf(stderr,"PACK_SUFFIX_AUDIT invalid read coordinates n=%d start=%d panelbegin=%d i=%d rr=%d R=%d\n",n,start,panelbegin,i,rr,R);
        std::abort();
      }
      int suffix=start+R;
      for(int r=0;r<R;++r) suffix=std::max(suffix,plain_begin[start+r]);
      if(i<suffix) {
        std::fprintf(stderr,"PACK_SUFFIX_AUDIT prefix read n=%d start=%d panelbegin=%d i=%d rr=%d suffix=%d\n",n,start,panelbegin,i,rr,suffix);
        std::abort();
      }
      const size_t z=size_t(start-panelbegin)*n*2+(size_t(i)*R+rr)*2;
      if(z+1>=packed.size()) {
        std::fprintf(stderr,"PACK_SUFFIX_AUDIT storage bound n=%d start=%d i=%d rr=%d\n",n,start,i,rr);
        std::abort();
      }
      const auto& r=rec[size_t(start+rr-panelbegin)*n+i];
      using U=UInt<T>;
      if(std::bit_cast<U>(packed[z])!=std::bit_cast<U>(r.a)||
         std::bit_cast<U>(packed[z+1])!=std::bit_cast<U>(-r.b)) {
        std::fprintf(stderr,"PACK_SUFFIX_AUDIT coefficient word mismatch n=%d start=%d panelbegin=%d i=%d rr=%d suffix=%d\n",n,start,panelbegin,i,rr,suffix);
        std::abort();
      }
    }
  }
  template<int R> __attribute__((always_inline)) inline T packed_a(int start,int panelbegin,int i,int rr,const Rotation<T>* rec){if constexpr(CG_PACKED){if constexpr(CG_PACK_SUFFIX_AUDIT)audit_packed_read<R>(start,panelbegin,i,rr,rec);return packed[size_t(start-panelbegin)*n*2+(size_t(i)*R+rr)*2];}else return rec[size_t(start+rr-panelbegin)*n+i].a;}
  template<int R> __attribute__((always_inline)) inline T packed_b(int start,int panelbegin,int i,int rr,const Rotation<T>* rec){if constexpr(CG_PACKED){if constexpr(CG_PACK_SUFFIX_AUDIT)audit_packed_read<R>(start,panelbegin,i,rr,rec);return packed[size_t(start-panelbegin)*n*2+(size_t(i)*R+rr)*2+1];}else return -rec[size_t(start+rr-panelbegin)*n+i].b;}
  template<int R,int K,int D=0,int RR=0> __attribute__((always_inline)) inline
  void wave32(__m512 (&top)[R],__m512 (&lower)[K],int start,int panelbegin,int base,const Rotation<T>* rec) {
    constexpr int k=D-RR;
    if constexpr(k>=0&&k<K){const auto&r=rec[size_t(start+RR-panelbegin)*n+base+k];__m512 old=top[RR];top[RR]=_mm512_fmadd_ps(_mm512_set1_ps(packed_a<R>(start,panelbegin,base+k,RR,rec)),lower[k],old);lower[k]=_mm512_fmadd_ps(_mm512_set1_ps(packed_b<R>(start,panelbegin,base+k,RR,rec)),old,lower[k]);}
    if constexpr(RR+1<R)wave32<R,K,D,RR+1>(top,lower,start,panelbegin,base,rec);
    else if constexpr(D+1<R+K-1)wave32<R,K,D+1,0>(top,lower,start,panelbegin,base,rec);
  }
  template<int R,int K,int D=0,int RR=0> __attribute__((always_inline)) inline
  void wave64(__m512d (&top)[R][2],__m512d (&lower)[K][2],int start,int panelbegin,int base,const Rotation<T>* rec) {
    constexpr int k=D-RR;
    if constexpr(k>=0&&k<K){const auto&r=rec[size_t(start+RR-panelbegin)*n+base+k];__m512d aa=_mm512_set1_pd(packed_a<R>(start,panelbegin,base+k,RR,rec)),bb=_mm512_set1_pd(packed_b<R>(start,panelbegin,base+k,RR,rec));for(int v=0;v<2;++v){__m512d old=top[RR][v];top[RR][v]=_mm512_fmadd_pd(aa,lower[k][v],old);lower[k][v]=_mm512_fmadd_pd(bb,old,lower[k][v]);}}
    if constexpr(RR+1<R)wave64<R,K,D,RR+1>(top,lower,start,panelbegin,base,rec);
    else if constexpr(D+1<R+K-1)wave64<R,K,D+1,0>(top,lower,start,panelbegin,base,rec);
  }

  template<int R,int K,int D=0,int RR=0> __attribute__((always_inline)) inline
  static void hoisted_wave32(__m512 (&top)[R],__m512 (&lower)[K],const T* __restrict coeff,int base) {
    constexpr int k=D-RR;
    if constexpr(k>=0&&k<K){__m512 old=top[RR];top[RR]=_mm512_fmadd_ps(_mm512_set1_ps(coeff[(size_t(base+k)*R+RR)*2]),lower[k],old);lower[k]=_mm512_fmadd_ps(_mm512_set1_ps(coeff[(size_t(base+k)*R+RR)*2+1]),old,lower[k]);}
    if constexpr(RR+1<R)hoisted_wave32<R,K,D,RR+1>(top,lower,coeff,base);
    else if constexpr(D+1<R+K-1)hoisted_wave32<R,K,D+1,0>(top,lower,coeff,base);
  }
  template<int R,int K,int D=0,int RR=0> __attribute__((always_inline)) inline
  static void hoisted_wave64(__m512d (&top)[R][2],__m512d (&lower)[K][2],const T* __restrict coeff,int base) {
    constexpr int k=D-RR;
    if constexpr(k>=0&&k<K){__m512d aa=_mm512_set1_pd(coeff[(size_t(base+k)*R+RR)*2]),bb=_mm512_set1_pd(coeff[(size_t(base+k)*R+RR)*2+1]);for(int v=0;v<2;++v){__m512d old=top[RR][v];top[RR][v]=_mm512_fmadd_pd(aa,lower[k][v],old);lower[k][v]=_mm512_fmadd_pd(bb,old,lower[k][v]);}}
    if constexpr(RR+1<R)hoisted_wave64<R,K,D,RR+1>(top,lower,coeff,base);
    else if constexpr(D+1<R+K-1)hoisted_wave64<R,K,D+1,0>(top,lower,coeff,base);
  }

  template<int R> __attribute__((noinline))
  static void hoisted_packed_span(T* __restrict tile,const T* __restrict coeff,int start,int first,int last) {
    if(first>=last) return;
    if constexpr(sizeof(T)==4) {
      __m512 top[R];
      #pragma GCC unroll 4
      for(int r=0;r<R;++r) top[r]=_mm512_loadu_ps((tile+size_t(start+r)*16));
      int base=first;
      if constexpr(CG_VICTIMS>1){constexpr int K=CG_VICTIMS;for(;base+K<=last;base+=K){__m512 lower[K];for(int k=0;k<K;++k)lower[k]=_mm512_loadu_ps((tile+size_t(base+k)*16));hoisted_wave32<R,K>(top,lower,coeff,base);for(int k=0;k<K;++k)_mm512_storeu_ps((tile+size_t(base+k)*16),lower[k]);}}
      for(int i=base;i<last;++i) {
        __m512 lower=_mm512_loadu_ps((tile+size_t(i)*16));
        #pragma GCC unroll 4
        for(int rr=0;rr<R;++rr) {
          __m512 old=top[rr];
          top[rr]=_mm512_fmadd_ps(_mm512_set1_ps(coeff[(size_t(i)*R+rr)*2]),lower,old);
          lower=_mm512_fmadd_ps(_mm512_set1_ps(coeff[(size_t(i)*R+rr)*2+1]),old,lower);
        }
        _mm512_storeu_ps((tile+size_t(i)*16),lower);
      }
      #pragma GCC unroll 4
      for(int r=0;r<R;++r) _mm512_storeu_ps((tile+size_t(start+r)*16),top[r]);
    } else {
      __m512d top[R][2];
      #pragma GCC unroll 2
      for(int r=0;r<R;++r) for(int v=0;v<2;++v) top[r][v]=_mm512_loadu_pd((tile+size_t(start+r)*16)+8*v);
      int base=first;
      if constexpr(CG_VICTIMS>1){constexpr int K=CG_VICTIMS;for(;base+K<=last;base+=K){__m512d lower[K][2];for(int k=0;k<K;++k)for(int v=0;v<2;++v)lower[k][v]=_mm512_loadu_pd((tile+size_t(base+k)*16)+8*v);hoisted_wave64<R,K>(top,lower,coeff,base);for(int k=0;k<K;++k)for(int v=0;v<2;++v)_mm512_storeu_pd((tile+size_t(base+k)*16)+8*v,lower[k][v]);}}
      for(int i=base;i<last;++i) {
        __m512d lower[2]={_mm512_loadu_pd((tile+size_t(i)*16)),_mm512_loadu_pd((tile+size_t(i)*16)+8)};
        #pragma GCC unroll 2
        for(int rr=0;rr<R;++rr) {
          __m512d aa=_mm512_set1_pd(coeff[(size_t(i)*R+rr)*2]),bb=_mm512_set1_pd(coeff[(size_t(i)*R+rr)*2+1]);
          #pragma GCC unroll 2
          for(int v=0;v<2;++v) {
            __m512d old=top[rr][v];
            top[rr][v]=_mm512_fmadd_pd(aa,lower[v],old);
            lower[v]=_mm512_fmadd_pd(bb,old,lower[v]);
          }
        }
        _mm512_storeu_pd((tile+size_t(i)*16),lower[0]); _mm512_storeu_pd((tile+size_t(i)*16)+8,lower[1]);
      }
      #pragma GCC unroll 2
      for(int r=0;r<R;++r) for(int v=0;v<2;++v) _mm512_storeu_pd((tile+size_t(start+r)*16)+8*v,top[r][v]);
    }
  }

  template<int R> __attribute__((noinline))
  void ordinary_span(int start,int panelbegin,int lo,int first,int last,const Rotation<T>* rec) {
    if(first>=last) return;
    if constexpr(CG_HOISTED_REPLAY && CG_PACKED && !CG_PACK_SUFFIX_AUDIT) {
      // One owned physical16-column matrix tile and one immutable coefficient
      // group reside in distinct private allocations; no external alias claim.
      T* const tile=row(0,lo);
      const T* const coeff=packed.data()+size_t(start-panelbegin)*n*2;
      hoisted_packed_span<R>(tile,coeff,start,first,last);
      return;
    }
    if constexpr(sizeof(T)==4) {
      __m512 top[R];
      #pragma GCC unroll 4
      for(int r=0;r<R;++r) top[r]=_mm512_loadu_ps(row(start+r,lo));
      int base=first;
      if constexpr(CG_VICTIMS>1){constexpr int K=CG_VICTIMS;for(;base+K<=last;base+=K){__m512 lower[K];for(int k=0;k<K;++k)lower[k]=_mm512_loadu_ps(row(base+k,lo));wave32<R,K>(top,lower,start,panelbegin,base,rec);for(int k=0;k<K;++k)_mm512_storeu_ps(row(base+k,lo),lower[k]);}}
      for(int i=base;i<last;++i) {
        __m512 lower=_mm512_loadu_ps(row(i,lo));
        #pragma GCC unroll 4
        for(int rr=0;rr<R;++rr) {
          const auto& r=rec[size_t(start+rr-panelbegin)*n+i];
          __m512 old=top[rr];
          top[rr]=_mm512_fmadd_ps(_mm512_set1_ps(packed_a<R>(start,panelbegin,i,rr,rec)),lower,old);
          lower=_mm512_fmadd_ps(_mm512_set1_ps(packed_b<R>(start,panelbegin,i,rr,rec)),old,lower);
        }
        _mm512_storeu_ps(row(i,lo),lower);
      }
      #pragma GCC unroll 4
      for(int r=0;r<R;++r) _mm512_storeu_ps(row(start+r,lo),top[r]);
    } else {
      __m512d top[R][2];
      #pragma GCC unroll 2
      for(int r=0;r<R;++r) for(int v=0;v<2;++v) top[r][v]=_mm512_loadu_pd(row(start+r,lo)+8*v);
      int base=first;
      if constexpr(CG_VICTIMS>1){constexpr int K=CG_VICTIMS;for(;base+K<=last;base+=K){__m512d lower[K][2];for(int k=0;k<K;++k)for(int v=0;v<2;++v)lower[k][v]=_mm512_loadu_pd(row(base+k,lo)+8*v);wave64<R,K>(top,lower,start,panelbegin,base,rec);for(int k=0;k<K;++k)for(int v=0;v<2;++v)_mm512_storeu_pd(row(base+k,lo)+8*v,lower[k][v]);}}
      for(int i=base;i<last;++i) {
        __m512d lower[2]={_mm512_loadu_pd(row(i,lo)),_mm512_loadu_pd(row(i,lo)+8)};
        #pragma GCC unroll 2
        for(int rr=0;rr<R;++rr) {
          const auto& r=rec[size_t(start+rr-panelbegin)*n+i];
          __m512d aa=_mm512_set1_pd(packed_a<R>(start,panelbegin,i,rr,rec)),bb=_mm512_set1_pd(packed_b<R>(start,panelbegin,i,rr,rec));
          #pragma GCC unroll 2
          for(int v=0;v<2;++v) {
            __m512d old=top[rr][v];
            top[rr][v]=_mm512_fmadd_pd(aa,lower[v],old);
            lower[v]=_mm512_fmadd_pd(bb,old,lower[v]);
          }
        }
        _mm512_storeu_pd(row(i,lo),lower[0]); _mm512_storeu_pd(row(i,lo)+8,lower[1]);
      }
      #pragma GCC unroll 2
      for(int r=0;r<R;++r) for(int v=0;v<2;++v) _mm512_storeu_pd(row(start+r,lo)+8*v,top[r][v]);
    }
  }

  template<int R> __attribute__((noinline)) void ordinary_diagonal_span(int start,int panelbegin,int lo,int first,int last,const Rotation<T>* rec){
    if constexpr(sizeof(T)==4){
      __m512 top[R];for(int rr=0;rr<R;++rr)top[rr]=_mm512_loadu_ps(row(start+rr,lo));
      for(int i=first;i<last;++i){__m512 lower=_mm512_loadu_ps(row(i,lo));__m512i lane=_mm512_set1_epi32(i-lo);__mmask16 m=__mmask16(1u<<(i-lo));
        #pragma GCC unroll 8
        for(int rr=0;rr<R;++rr){const auto&r=rec[size_t(start+rr-panelbegin)*n+i];__m512 old=top[rr];float v=_mm_cvtss_f32(_mm512_castps512_ps128(_mm512_permutexvar_ps(lane,old))),w=_mm_cvtss_f32(_mm512_castps512_ps128(_mm512_permutexvar_ps(lane,lower)));top[rr]=_mm512_fmadd_ps(_mm512_set1_ps(r.a),lower,old);lower=_mm512_fmadd_ps(_mm512_set1_ps(-r.b),old,lower);float a,b;diagonal(r,v,w,i,a,b);top[rr]=_mm512_mask_mov_ps(top[rr],m,_mm512_set1_ps(a));lower=_mm512_mask_mov_ps(lower,m,_mm512_set1_ps(b));}
        _mm512_storeu_ps(row(i,lo),lower);
      }
      for(int rr=0;rr<R;++rr)_mm512_storeu_ps(row(start+rr,lo),top[rr]);
    }else{
      __m512d top[R][2];for(int rr=0;rr<R;++rr)for(int v=0;v<2;++v)top[rr][v]=_mm512_loadu_pd(row(start+rr,lo)+8*v);
      for(int i=first;i<last;++i){int half=(i-lo)/8;__m512i lane=_mm512_set1_epi64((i-lo)%8);__mmask8 m=__mmask8(1u<<((i-lo)%8));__m512d lower[2]={_mm512_loadu_pd(row(i,lo)),_mm512_loadu_pd(row(i,lo)+8)};
        #pragma GCC unroll 8
        for(int rr=0;rr<R;++rr){const auto&r=rec[size_t(start+rr-panelbegin)*n+i];double v=_mm_cvtsd_f64(_mm512_castpd512_pd128(_mm512_permutexvar_pd(lane,top[rr][half]))),w=_mm_cvtsd_f64(_mm512_castpd512_pd128(_mm512_permutexvar_pd(lane,lower[half])));__m512d aa=_mm512_set1_pd(r.a),bb=_mm512_set1_pd(-r.b);
          #pragma GCC unroll 2
          for(int k=0;k<2;++k){__m512d old=top[rr][k];top[rr][k]=_mm512_fmadd_pd(aa,lower[k],old);lower[k]=_mm512_fmadd_pd(bb,old,lower[k]);}double a,b;diagonal(r,v,w,i,a,b);top[rr][half]=_mm512_mask_mov_pd(top[rr][half],m,_mm512_set1_pd(a));lower[half]=_mm512_mask_mov_pd(lower[half],m,_mm512_set1_pd(b));}
        _mm512_storeu_pd(row(i,lo),lower[0]);_mm512_storeu_pd(row(i,lo)+8,lower[1]);
      }
      for(int rr=0;rr<R;++rr)for(int v=0;v<2;++v)_mm512_storeu_pd(row(start+rr,lo)+8*v,top[rr][v]);
    }
  }
  template<int R> void replay_group(int start,int panelbegin,int lo,int hi,const Rotation<T>* rec) {
    for(int j=start;j<start+R;++j) for(int i=j+1;i<start+R;++i)
      update(rec[size_t(j-panelbegin)*n+i],j,i,lo,hi,true);
    int first=start+R;
    if(hi-lo!=16) { mixed_span<R>(start,panelbegin,lo,hi,first,n,rec); return; }
    int suffix=first;
    for(int r=0;r<R;++r) suffix=std::max(suffix,plain_begin[start+r]);
    mixed_span<R>(start,panelbegin,lo,hi,first,suffix,rec);
    ordinary_span<R>(start,panelbegin,lo,suffix,std::max(suffix,lo),rec);
    if(CG_DIAG&&suffix<=lo)ordinary_diagonal_span<R>(start,panelbegin,lo,lo,hi,rec);
    else mixed_span<R>(start,panelbegin,lo,hi,std::max(suffix,lo),std::max(suffix,hi),rec);
    ordinary_span<R>(start,panelbegin,lo,std::max(suffix,hi),n,rec);
  }


  // first..last is within this group's ordinary suffix. Retain ORIGINAL
  // suffix<=lo diagonal classifier even when a strip begins inside that tile.
  template<int R> void composition_single_range(int start,int panelbegin,int lo,int hi,int suffix,int first,int last,const Rotation<T>* rec) {
    if(first>=last)return;
    ordinary_span<R>(start,panelbegin,lo,first,std::min(last,lo),rec);
    const int a=std::max(first,lo),b=std::min(last,hi);
    if(a<b) {
      if(CG_DIAG&&suffix<=lo)ordinary_diagonal_span<R>(start,panelbegin,lo,a,b,rec);
      else mixed_span<R>(start,panelbegin,lo,hi,a,b,rec);
    }
    ordinary_span<R>(start,panelbegin,lo,std::max(first,hi),last,rec);
  }
  template<int R> void composition_single_panel(int first,int end,int lo,int hi,const Rotation<T>* rec) {
    auto original=[&] {
      int j=first;
      for(;j+R<=end;j+=R)replay_group<R>(j,first,lo,hi,rec);
      for(;j<end;++j)for(int i=j+1;i<n;++i)update(rec[size_t(j-first)*n+i],j,i,lo,hi,true);
    };
    if constexpr(CG_COMPOSITION_STRIPS && CG_PACKED && !CG_PACK_SUFFIX_AUDIT) {
      if(n>=CG_COMPOSITION_STRIP_MIN_N&&hi-lo==16&&end-first>=2*R&&(end-first)%R==0) {
        int boundary=end;
        for(int j=first;j<end;++j)boundary=std::max(boundary,plain_begin[j]);
        if(boundary<n) {
          // Finish all later pivot rows and every mixed gate before moving
          // any early group's suffix beyond this common dependency seal.
          for(int start=first;start<end;start+=R) {
            for(int j=start;j<start+R;++j)for(int i=j+1;i<start+R;++i)update(rec[size_t(j-first)*n+i],j,i,lo,hi,true);
            int suffix=start+R;for(int rr=0;rr<R;++rr)suffix=std::max(suffix,plain_begin[start+rr]);
            mixed_span<R>(start,first,lo,hi,start+R,suffix,rec);
            composition_single_range<R>(start,first,lo,hi,suffix,suffix,boundary,rec);
          }
          for(int lowrow=boundary;lowrow<n;) {
            const int highrow=lowrow+std::min(CG_COMPOSITION_STRIP_ROWS,n-lowrow);
            for(int start=first;start<end;start+=R) {
              int suffix=start+R;for(int rr=0;rr<R;++rr)suffix=std::max(suffix,plain_begin[start+rr]);
              composition_single_range<R>(start,first,lo,hi,suffix,lowrow,highrow,rec);
            }
            lowrow=highrow;
          }
          return;
        }
      }
    }
    original();
  }

  void rhs_gate(const Rotation<T>& r,int j,int i) {
    if(!r.form) return;
    if(flags&16) {
      T v=rhs[j].h,w=rhs[i].h,x,y;
      if(r.form==1) { x=std::fma(r.a,w,v); y=std::fma(-r.b,v,w); }
      else { x=std::fma(r.a,v,w); y=std::fma(r.b,w,-v); }
      rhs[j]={encode(x,r.st),0}; rhs[i]={encode(y,r.sb),0}; return;
    }
    auto v=rhs[j],w=rhs[i];
    if(r.form==1) { rhs[j]=correct(r.a,w,v,true); rhs[i]=correct(-r.b,v,w,true); }
    else { rhs[j]=correct(r.a,v,w,true); rhs[i]=correct(r.b,w,neg(v),true); }
    rhs[j]=encode(rhs[j],r.st); rhs[i]=encode(rhs[i],r.sb);
  }

  // Sole RHS owner: carry this pivot through the same ordered victim gates.
  // No coefficient/replay worker reads RHS; the final replay join publishes it.
  CG_ALWAYS_INLINE void rhs_column_cached(const Rotation<T>* rec,int j) {
    Pair<T> top=rhs[j];
    for(int i=j+1;i<n;++i) {
      const auto& r=rec[i];
      if(!r.form) continue;
      const auto v=top,w=rhs[i];
      if(flags&16) {
        T x,y;
        if(r.form==1) { x=std::fma(r.a,w.h,v.h); y=std::fma(-r.b,v.h,w.h); }
        else { x=std::fma(r.a,v.h,w.h); y=std::fma(r.b,w.h,-v.h); }
        top={encode(x,r.st),0}; rhs[i]={encode(y,r.sb),0};
      } else {
        Pair<T> a,b;
        if(r.form==1) { a=correct(r.a,w,v,true); b=correct(-r.b,v,w,true); }
        else { a=correct(r.a,v,w,true); b=correct(r.b,w,neg(v),true); }
        top=encode(a,r.st); rhs[i]=encode(b,r.sb);
      }
    }
    rhs[j]=top;
  }

  struct ReplayJob;
  struct CoefficientJob { Workspace* ws; int first,end; ReplayJob* tail_replay=nullptr; };
  static void coefficient_callback(void* raw,int worker) {
    auto& job=*static_cast<CoefficientJob*>(raw);
    job.ws->coefficient_columns(job.first,job.end,worker);
    // A retiring stream may replay only after this panel's priority tile(s)
    // were acquired by reduction(). Remaining trailing columns are disjoint.
    if constexpr(CG_SCHEDULE==1)
      if(job.tail_replay) replay_callback(job.tail_replay,-1);
  }
  void coefficient_columns(int first,int end,int worker) {
    int C=coefficient_team.size();
    auto& count=counters[worker].value;
    auto published=[&](int i) { return std::min(n-1,16*(i/16+1)-1); };
    auto wait=[&](int stage,int i) {
      if(C==1) return true;
      int need=published(i);
      while(progress[stage].value.load(std::memory_order_acquire)<need) {
        if(stage_error.load(std::memory_order_acquire)) return false;
        _mm_pause();
      }
      return true;
    };
    for(int j=first+worker;j<end;j+=C) {
      if(j>first&&!wait(j-1,j+1)) return;
      if(stage_error.load(std::memory_order_acquire)) return;
      plain_begin[j]=j+1;
      T ell=low[j],cached_a=at(j,j),cached_f=weight[j];
      for(int i=j+1;i<n;++i) {
        if(j>first&&!wait(j-1,i)) return;
        Rotation<T> r;
        if constexpr(CG_CACHE){r=generate_cached(cached_a,ell,at(i,j),cached_f,weight[i],count);if(r.form)at(i,j)=0;}
        else r=generate(j,i,ell,count);
        records[size_t(j-first)*n+i]=r;
        if(r.form!=1||r.st||r.sb) plain_begin[j]=i+1;
        if(r.form) {
          update(r,j,i,j+1,end,false);
          if constexpr(CG_CACHE)cached_a=encode(cached_a,r.st);else at(j,j)=encode(at(j,j),r.st); ell=encode(ell,r.st);
        }
        if(i==n-1||i%16==15) progress[j].value.store(i,std::memory_order_release);
      }
      low[j]=ell;
      if constexpr(CG_CACHE){at(j,j)=cached_a;weight[j]=cached_f;}
      if(!std::isfinite(at(j,j))) {
        int want=j+1,old=stage_error.load();
        while((old==0||want<old)&&!stage_error.compare_exchange_weak(old,want)) {}
        return;
      }
      // Empty final stage also publishes completion for a possible successor.
      progress[j].value.store(n-1,std::memory_order_release);
    }
  }
  void rank_scalar(int j,int i,int first,int end) {
    auto& count=counters[0].value; T ell=low[j]; auto r=generate(j,i,ell,count);
    records[size_t(j-first)*n+i]=r;
    if(r.form!=1||r.st||r.sb) plain_begin[j]=i+1;
    if(r.form) { update(r,j,i,j+1,end,false);at(j,j)=encode(at(j,j),r.st);ell=encode(ell,r.st); }
    low[j]=ell;
  }

  void rank_wide(int j,int rank,int first,int end) {
    using O=LaneOps<T>;using V=typename O::V;constexpr int L=O::count;
    alignas(64) T aa[L],ll[L],zz[L],ff[L],gg[L];
    for(int k=0;k<L;++k){int p=j+k,i=rank-p;aa[k]=at(p,p);ll[k]=low[p];zz[k]=at(i,p);ff[k]=weight[p];gg[k]=weight[i];}
    V a=O::load(aa),ell=O::load(ll),z=O::load(zz),f=O::load(ff),g=O::load(gg),zero=O::set(0),one=O::set(1),max=O::set(std::numeric_limits<T>::max());
    V finite=O::ge(max,O::abs(a));finite=O::and_(finite,O::ge(max,O::abs(ell)));finite=O::and_(finite,O::ge(max,O::abs(z)));finite=O::and_(finite,O::ge(max,O::abs(f)));finite=O::and_(finite,O::ge(max,O::abs(g)));
    if(O::mask(finite)!=((1<<L)-1)){for(int k=0;k<L;++k)rank_scalar(j+k,rank-j-k,first,end);return;}
    V active=O::ne(z,zero),ordinary=O::and_(O::ne(a,zero),O::ge(O::abs(a),O::abs(z)));
    V den=O::select(active,O::select(ordinary,a,z),one),dl=O::select(ordinary,ell,zero),num=O::select(ordinary,z,a),nl=O::select(ordinary,zero,ell);
    V q=O::div(num,den),res=O::fma(O::neg(q),den,num),tail=O::fma(O::neg(q),dl,nl),beta=O::add(q,O::div(O::add(res,tail),den));
    V ft=O::select(ordinary,f,g),gt=O::select(ordinary,g,f),alpha=O::mul(O::div(ft,gt),beta);
    V h=O::fma(alpha,beta,one),fn=O::mul(ft,h),gn=O::mul(gt,h);
    auto fast=[&](V a,V b){V sum=O::add(a,b),m=O::ge(O::abs(a),O::abs(b)),big=O::select(m,a,b),small=O::select(m,b,a);return std::pair<V,V>{sum,O::sub(small,O::sub(sum,big))};};
    V ph=O::mul(alpha,num),pl=O::fma(alpha,num,O::neg(ph));auto ss=fast(den,ph);
    V correction=O::add(O::add(pl,ss.second),O::fma(alpha,nl,dl));auto pivot=fast(ss.first,correction);
    alignas(64) T av[L],bv[L],fv[L],gv[L],hi[L],lo[L];O::store(av,alpha);O::store(bv,beta);O::store(fv,fn);O::store(gv,gn);O::store(hi,pivot.first);O::store(lo,pivot.second);int mask=O::mask(ordinary),am=O::mask(active);
    #pragma GCC unroll 16
    for(int k=0;k<L;++k){int p=j+k,i=rank-p;Rotation<T> r;
      if(am&(1<<k)){auto& count=counters[0].value;r.form=(mask&(1<<k))?1:2;r.a=av[k];r.b=bv[k];++count.active;if(r.form==2)++count.exchange;r.st=maintain(fv[k],count);r.sb=maintain(gv[k],count);weight[p]=fv[k];weight[i]=gv[k];at(p,p)=hi[k];at(i,p)=0;records[size_t(p-first)*n+i]=r;if(r.form!=1||r.st||r.sb)plain_begin[p]=i+1;update(r,p,i,p+1,end,false);at(p,p)=encode(at(p,p),r.st);low[p]=encode(lo[k],r.st);}
      else {records[size_t(p-first)*n+i]=r;plain_begin[p]=i+1;}
    }
  }

  void rank_state(int j,int rank,int first,int end,typename LaneOps<T>::V& a,typename LaneOps<T>::V& ell,typename LaneOps<T>::V& f) {
    using O=LaneOps<T>;using V=typename O::V;constexpr int L=O::count;
    alignas(64) T aa[L],ll[L],zz[L],ff[L],gg[L];
    for(int k=0;k<L;++k){int p=j+k,i=rank-p;zz[k]=at(i,p);gg[k]=weight[i];}
    V z=O::load(zz),g=O::load(gg),zero=O::set(0),one=O::set(1),max=O::set(std::numeric_limits<T>::max());
    V finite=O::ge(max,O::abs(a));finite=O::and_(finite,O::ge(max,O::abs(ell)));finite=O::and_(finite,O::ge(max,O::abs(z)));finite=O::and_(finite,O::ge(max,O::abs(f)));finite=O::and_(finite,O::ge(max,O::abs(g)));
    if(O::mask(finite)!=((1<<L)-1)){O::store(aa,a);O::store(ll,ell);O::store(ff,f);for(int k=0;k<L;++k){at(j+k,j+k)=aa[k];low[j+k]=ll[k];weight[j+k]=ff[k];}rank_wide(j,rank,first,end);for(int k=0;k<L;++k){aa[k]=at(j+k,j+k);ll[k]=low[j+k];ff[k]=weight[j+k];}a=O::load(aa);ell=O::load(ll);f=O::load(ff);return;}
    V active=O::ne(z,zero),ordinary=O::and_(O::ne(a,zero),O::ge(O::abs(a),O::abs(z)));
    V den=O::select(active,O::select(ordinary,a,z),one),dl=O::select(ordinary,ell,zero),num=O::select(ordinary,z,a),nl=O::select(ordinary,zero,ell);
    V q=O::div(num,den),res=O::fma(O::neg(q),den,num),tail=O::fma(O::neg(q),dl,nl),beta=O::add(q,O::div(O::add(res,tail),den));
    V ft=O::select(ordinary,f,g),gt=O::select(ordinary,g,f),alpha=O::mul(O::div(ft,gt),beta);
    V h=O::fma(alpha,beta,one),fn=O::mul(ft,h),gn=O::mul(gt,h);
    auto fast=[&](V a,V b){V sum=O::add(a,b),m=O::ge(O::abs(a),O::abs(b)),big=O::select(m,a,b),small=O::select(m,b,a);return std::pair<V,V>{sum,O::sub(small,O::sub(sum,big))};};
    V ph=O::mul(alpha,num),pl=O::fma(alpha,num,O::neg(ph));auto ss=fast(den,ph);
    V correction=O::add(O::add(pl,ss.second),O::fma(alpha,nl,dl));auto pivot=fast(ss.first,correction);
    pivot.first=O::select(active,pivot.first,a);pivot.second=O::select(active,pivot.second,ell);fn=O::select(active,fn,f);
    alignas(64) T av[L],bv[L],fv[L],gv[L],hi[L],lo[L];O::store(av,alpha);O::store(bv,beta);O::store(fv,fn);O::store(gv,gn);O::store(hi,pivot.first);O::store(lo,pivot.second);int mask=O::mask(ordinary),am=O::mask(active);
    #pragma GCC unroll 16
    for(int k=0;k<L;++k){int p=j+k,i=rank-p;Rotation<T> r;
      if(am&(1<<k)){auto& count=counters[0].value;r.form=(mask&(1<<k))?1:2;r.a=av[k];r.b=bv[k];++count.active;if(r.form==2)++count.exchange;r.st=maintain(fv[k],count);r.sb=maintain(gv[k],count);weight[i]=gv[k];at(i,p)=0;records[size_t(p-first)*n+i]=r;if(r.form!=1||r.st||r.sb)plain_begin[p]=i+1;update(r,p,i,p+1,end,false);hi[k]=encode(hi[k],r.st);lo[k]=encode(lo[k],r.st);}
      else {records[size_t(p-first)*n+i]=r;plain_begin[p]=i+1;}
    }
    a=O::load(hi);ell=O::load(lo);f=O::load(fv);
  }

  void rank_panel(int first,int end) {
    for(int j=first;j<end;++j)plain_begin[j]=j+1;
    auto one_rank=[&](int rank){int j=std::max(first,rank>=n?rank-n+1:0),last=std::min(end,(rank+1)/2);if constexpr(CG_WIDE){constexpr int L=LaneOps<T>::count;for(;j+L<=last;j+=L)rank_wide(j,rank,first,end);}for(;j<last;++j)rank_scalar(j,rank-j,first,end);};
    int rank=2*first+1;
    if constexpr(CG_PERSIST){
      using O=LaneOps<T>;using V=typename O::V;constexpr int L=O::count,G=16/L;
      if(end-first==16&&2*end-1<n+first){
        for(;rank<2*end-1;++rank)one_rank(rank);
        V a[G],ell[G],f[G];alignas(64)T aa[L],ee[L],ff[L];
        for(int g=0;g<G;++g){for(int k=0;k<L;++k){int j=first+g*L+k;aa[k]=at(j,j);ee[k]=low[j];ff[k]=weight[j];}a[g]=O::load(aa);ell[g]=O::load(ee);f[g]=O::load(ff);}
        for(;rank<n+first;++rank)for(int g=0;g<G;++g)rank_state(first+g*L,rank,first,end,a[g],ell[g],f[g]);
        for(int g=0;g<G;++g){O::store(aa,a[g]);O::store(ee,ell[g]);O::store(ff,f[g]);for(int k=0;k<L;++k){int j=first+g*L+k;at(j,j)=aa[k];low[j]=ee[k];weight[j]=ff[k];}}
      }
    }
    for(;rank<end+n-1;++rank)one_rank(rank);
    for(int j=first;j<end;++j)if(!std::isfinite(at(j,j))){stage_error.store(j+1);return;}
  }


  struct ReplayJob {
    Workspace* ws; int first,end,last_tile,priority_end;
    const Rotation<T>* rec;
    std::atomic<int> next_tile{0},priority_remaining{0};
  };
  static void replay_callback(void* raw,int worker) {
    auto& job=*static_cast<ReplayJob*>(raw); auto& w=*job.ws;
    if(worker==0) for(int j=job.first;j<job.end;++j) {
      if constexpr(CG_MICRO_RHS_CACHE)
        w.rhs_column_cached(job.rec+size_t(j-job.first)*w.n,j);
      else for(int i=j+1;i<w.n;++i)
        w.rhs_gate(job.rec[size_t(j-job.first)*w.n+i],j,i);
    }
    for(;;) {
      int tile=job.next_tile.fetch_add(1,std::memory_order_relaxed);
      if(tile>=job.last_tile) break;
      int lo=std::max(job.end,16*tile),hi=std::min(w.n,16*(tile+1));
      constexpr int R=sizeof(T)==4?CG_R32:CG_R64;
      w.template composition_single_panel<R>(job.first,job.end,lo,hi,job.rec);
      if(tile<job.priority_end) job.priority_remaining.fetch_sub(1,std::memory_order_acq_rel);
    }
  }
  static void replay_help(void* raw,int){replay_callback(raw,-1);}
  struct PreparationJob {
    Workspace* ws; int first,end,groups,chunks;
    std::atomic<int> next{0};
  };
  void preparation_metadata(int first,int end,int j) {
    constexpr int R=sizeof(T)==4?CG_R32:CG_R64;
        auto& rows=mixed_rows[j-first]; rows.clear();
        if constexpr(CG_METADATA) {
          const int begin=j+R;
          int suffix=begin;
          for(int rr=0;rr<R;++rr) suffix=std::max(suffix,plain_begin[j+rr]);
          mixed_prefix_end[j-first]=suffix;
          int dense_end=begin;
          if constexpr(CG_METADATA>=2) {
            // Stop at the first all-identity row. Each scanned row needs only
            // one active record; mixed replay retains each individual guard.
            for(;dense_end<suffix;++dense_end) {
              bool active=false;
              for(int rr=0;rr<R;++rr) active=active||records[size_t(j+rr-first)*n+dense_end].form!=0;
              if(!active) break;
            }
          }
          mixed_dense_end[j-first]=dense_end;
          for(int i=dense_end;i<suffix;++i) {
            bool active=false;
            for(int rr=0;rr<R;++rr) active=active||records[size_t(j+rr-first)*n+i].form!=0;
            if(active) rows.push_back(i);
          }
        } else {
          for(int i=j+R;i<n;++i) {
            bool active=false;
            for(int r=0;r<R;++r) active=active||records[size_t(j+r-first)*n+i].form!=0;
            if(active) rows.push_back(i);
          }
        }
  }

  __attribute__((always_inline)) inline
  void preparation_pack_span(int first,int j,int begin,int last) {
    constexpr int R=sizeof(T)==4?CG_R32:CG_R64;
    if constexpr(CG_PACK_SUFFIX_ONLY) {
      // Same bound as replay_group; plain_begin is already final/read-only.
      // Recompute locally so packed tasks do not depend on metadata tasks.
      int suffix=j+R;
      for(int rr=0;rr<R;++rr) suffix=std::max(suffix,plain_begin[j+rr]);
      begin=std::max(begin,suffix);
    }
    if constexpr(sizeof(T)==4 && R==16 && CG_PREPARATION_PACK32!=0) {
      static_assert(std::is_standard_layout_v<Rotation<float>>);
      static_assert(std::is_trivially_copyable_v<Rotation<float>>);
      static_assert(sizeof(Rotation<float>)==20);
      static_assert(offsetof(Rotation<float>,a)==0 && offsetof(Rotation<float>,b)==4);
      const __m256 signs=_mm256_setr_ps(0.f,-0.f,0.f,-0.f,0.f,-0.f,0.f,-0.f);
      if constexpr(CG_PREPARATION_PACK32==1) {
        // One victim: gather a/b from four pivot streams, then store all
        // eight unchanged/sign-flipped words in their original packed order.
        const int stride=n*5; // sizeof(record)/sizeof(float), n<=100000.
        const __m256i ix=_mm256_setr_epi32(0,1,stride,stride+1,2*stride,2*stride+1,3*stride,3*stride+1);
        for(int i=begin;i<last;++i) for(int rr=0;rr<16;rr+=4) {
          const float* src=&records[size_t(j+rr-first)*n+i].a;
          __m256 pairs=_mm256_xor_ps(_mm256_i32gather_ps(src,ix,4),signs);
          size_t z=size_t(j-first)*n*2+(size_t(i)*16+rr)*2;
          _mm256_storeu_ps(packed.data()+z,pairs);
        }
        return;
      } else {
        const __m256i ix=_mm256_setr_epi32(0,1,5,6,10,11,15,16);
        int i=begin;
        for(;i+4<=last;i+=4) for(int rr=0;rr<16;rr+=4) {
          __m256d p[4];
          for(int q=0;q<4;++q) {
            __m256 pairs;
            if constexpr(CG_PREPARATION_PACK32==2) {
              const float* src=&records[size_t(j+rr+q-first)*n+i].a;
              pairs=_mm256_i32gather_ps(src,ix,4);
            } else {
              // Copy leading object-representation bytes of four complete
              // record objects. No aliasing dereference or FP conversion.
              uint64_t words[4];
              for(int v=0;v<4;++v) {
                const auto& r=records[size_t(j+rr+q-first)*n+i+v];
                std::memcpy(words+v,&r,sizeof(uint64_t));
              }
              std::memcpy(&pairs,words,sizeof(pairs));
            }
            p[q]=_mm256_castps_pd(_mm256_xor_ps(pairs,signs));
          }
          // Treat each a/-b pair as one opaque64-bit item. These are pure
          // word shuffles; neither float nor double arithmetic is executed.
          __m256d t0=_mm256_unpacklo_pd(p[0],p[1]);
          __m256d t1=_mm256_unpackhi_pd(p[0],p[1]);
          __m256d t2=_mm256_unpacklo_pd(p[2],p[3]);
          __m256d t3=_mm256_unpackhi_pd(p[2],p[3]);
          __m256d out[4]={_mm256_permute2f128_pd(t0,t2,0x20),
                          _mm256_permute2f128_pd(t1,t3,0x20),
                          _mm256_permute2f128_pd(t0,t2,0x31),
                          _mm256_permute2f128_pd(t1,t3,0x31)};
          for(int v=0;v<4;++v) {
            size_t z=size_t(j-first)*n*2+(size_t(i+v)*16+rr)*2;
            _mm256_storeu_ps(packed.data()+z,_mm256_castpd_ps(out[v]));
          }
        }
        // Original scalar copy for the last0..3victims in this owned chunk.
        for(;i<last;++i) for(int rr=0;rr<R;++rr) {
          const auto& r=records[size_t(j+rr-first)*n+i];
          size_t z=size_t(j-first)*n*2+(size_t(i)*R+rr)*2;
          packed[z]=r.a;packed[z+1]=-r.b;
        }
        return;
      }
    }
    // Exact original scalar source, including the unchanged f64 path.
    for(int i=begin;i<last;++i) for(int rr=0;rr<R;++rr) {
      const auto& r=records[size_t(j+rr-first)*n+i];
      size_t z=size_t(j-first)*n*2+(size_t(i)*R+rr)*2;
      packed[z]=r.a;packed[z+1]=-r.b;
    }
  }

  static void preparation_callback(void* raw,int) {
    auto& job=*static_cast<PreparationJob*>(raw); auto& w=*job.ws;
    constexpr int R=sizeof(T)==4?CG_R32:CG_R64;
    const int total=job.groups*(1+(CG_PACKED?job.chunks:0));
    for(;;) {
      int task=job.next.fetch_add(1,std::memory_order_relaxed);
      if(task>=total) break;
      if(task<job.groups) w.preparation_metadata(job.first,job.end,job.first+task*R);
      else if constexpr(CG_PACKED) {
        const int packed_task=task-job.groups;
        const int j=job.first+(packed_task/job.chunks)*R;
        const int begin=std::max(j+R,(packed_task%job.chunks)*CG_PREPARATION_ROWS);
        const int last=std::min(w.n,(packed_task%job.chunks+1)*CG_PREPARATION_ROWS);
        w.preparation_pack_span(job.first,j,begin,last);
      }
    }
  }

  CG_ALWAYS_INLINE void prepare_replay_panel(int first,int end) {
    constexpr int R=sizeof(T)==4?CG_R32:CG_R64;
      if constexpr(CG_PARALLEL_PREPARATION) {
        PreparationJob prep{this,first,end,(end-first)/R,(n+CG_PREPARATION_ROWS-1)/CG_PREPARATION_ROWS};
        // Both prior callbacks are joined. The two existing teams have a
        // combined8participants (including caller) and share independent
        // metadata groups and disjoint packed-word intervals. No RHS work.
        replay_team.start(preparation_callback,&prep);
        coefficient_team.run(preparation_callback,&prep);
        replay_team.join();
      } else {
      for(int j=first;j+R<=end;j+=R) {
        auto& rows=mixed_rows[j-first]; rows.clear();
        if constexpr(CG_METADATA) {
          const int begin=j+R;
          int suffix=begin;
          for(int rr=0;rr<R;++rr) suffix=std::max(suffix,plain_begin[j+rr]);
          mixed_prefix_end[j-first]=suffix;
          int dense_end=begin;
          if constexpr(CG_METADATA>=2) {
            // Stop at the first all-identity row. Each scanned row needs only
            // one active record; mixed replay retains each individual guard.
            for(;dense_end<suffix;++dense_end) {
              bool active=false;
              for(int rr=0;rr<R;++rr) active=active||records[size_t(j+rr-first)*n+dense_end].form!=0;
              if(!active) break;
            }
          }
          mixed_dense_end[j-first]=dense_end;
          for(int i=dense_end;i<suffix;++i) {
            bool active=false;
            for(int rr=0;rr<R;++rr) active=active||records[size_t(j+rr-first)*n+i].form!=0;
            if(active) rows.push_back(i);
          }
        } else {
          for(int i=j+R;i<n;++i) {
            bool active=false;
            for(int r=0;r<R;++r) active=active||records[size_t(j+r-first)*n+i].form!=0;
            if(active) rows.push_back(i);
          }
        }
      }
      // Previous replay has joined. One packed panel can now be reused safely;
      // generation of the next panel does not modify this buffer.
      if constexpr(CG_PACKED)for(int j=first;j+R<=end;j+=R) preparation_pack_span(first,j,j+R,n);
      }
  }

  // Execute precisely one old-panel tile. No RHS work is performed here.
  // A positive range check avoids repeated fetch_add on an exhausted queue.
  static bool shared_replay_tile(ReplayJob& job) {
    if(job.next_tile.load(std::memory_order_relaxed)>=job.last_tile) return false;
    int tile=job.next_tile.fetch_add(1,std::memory_order_relaxed);
    if(tile>=job.last_tile) return false;
    auto& w=*job.ws;
    int lo=std::max(job.end,16*tile),hi=std::min(w.n,16*(tile+1));
    constexpr int R=sizeof(T)==4?CG_R32:CG_R64;
    w.template composition_single_panel<R>(job.first,job.end,lo,hi,job.rec);
    if(tile<job.priority_end) job.priority_remaining.fetch_sub(1,std::memory_order_acq_rel);
    return true;
  }
  struct SharedJob {
    Workspace* ws; int first,end; ReplayJob* previous;
    std::atomic<int> completed{0};
  };
  bool shared_coefficient_chunk(SharedJob& job,int worker) {
    if(stage_error.load(std::memory_order_acquire)) return false;
    // Readiness includes the whole victim chunk. Thus adjacent columns can
    // never access the same victim row concurrently; their pivot rows differ.
    for(int j=job.first;j<job.end;++j) {
      auto& state=shared_columns[j-job.first];
      if(state.owned.load(std::memory_order_relaxed)) continue;
      int cursor=state.next_row.load(std::memory_order_acquire);
      if(cursor>n) continue;
      int last=std::min(n,(cursor/CG_SCHED_ROWS+1)*CG_SCHED_ROWS);
      if(j>job.first&&progress[j-1].value.load(std::memory_order_acquire)<last-1) continue;
      bool free=false;
      if(!state.owned.compare_exchange_strong(free,true,std::memory_order_acquire,std::memory_order_relaxed)) continue;
      cursor=state.next_row.load(std::memory_order_relaxed);
      if(cursor>n) { state.owned.store(false,std::memory_order_release);continue; }
      last=std::min(n,(cursor/CG_SCHED_ROWS+1)*CG_SCHED_ROWS);
      if(stage_error.load(std::memory_order_acquire)||
         (j>job.first&&progress[j-1].value.load(std::memory_order_acquire)<last-1)) {
        state.owned.store(false,std::memory_order_release);continue;
      }
      auto& count=counters[worker].value;
      T ell=low[j],cached_a=at(j,j),cached_f=weight[j];
      for(int i=cursor;i<last;++i) {
        Rotation<T> r;
        if constexpr(CG_CACHE){r=generate_cached(cached_a,ell,at(i,j),cached_f,weight[i],count);if(r.form)at(i,j)=0;}
        else r=generate(j,i,ell,count);
        records[size_t(j-job.first)*n+i]=r;
        if(r.form!=1||r.st||r.sb) plain_begin[j]=i+1;
        if(r.form) {
          update(r,j,i,j+1,job.end,false);
          if constexpr(CG_CACHE)cached_a=encode(cached_a,r.st);else at(j,j)=encode(at(j,j),r.st);ell=encode(ell,r.st);
        }
        if(i==n-1||i%16==15) progress[j].value.store(i,std::memory_order_release);
      }
      // These are stores of already rounded T words, not new operations.
      low[j]=ell;
      if constexpr(CG_CACHE){at(j,j)=cached_a;weight[j]=cached_f;}
      if(last==n) {
        if(!std::isfinite(at(j,j))) {
          int want=j+1,old=stage_error.load();
          while((old==0||want<old)&&!stage_error.compare_exchange_weak(old,want)) {}
        }
        progress[j].value.store(n-1,std::memory_order_release);
        state.next_row.store(n+1,std::memory_order_relaxed);
        job.completed.fetch_add(1,std::memory_order_release);
      } else state.next_row.store(last,std::memory_order_relaxed);
      state.owned.store(false,std::memory_order_release);
      return true;
    }
    return false;
  }
  static void shared_callback(void* raw,int worker) {
    auto& job=*static_cast<SharedJob*>(raw);auto& w=*job.ws;
    // Each old job is supplied to exactly one joined shared phase. Worker0
    // remains the sole RHS owner, in identical panel/pivot/victim order.
    if(worker==0&&job.previous)
      for(int j=job.previous->first;j<job.previous->end;++j) {
        if constexpr(CG_MICRO_RHS_CACHE)
          w.rhs_column_cached(job.previous->rec+size_t(j-job.previous->first)*w.n,j);
        else for(int i=j+1;i<w.n;++i)
          w.rhs_gate(job.previous->rec[size_t(j-job.previous->first)*w.n+i],j,i);
      }
    const int reserve=std::min(CG_SCHED_RESERVED,std::max(1,w.coefficient_team.size()-1));
    for(;;) {
      bool prefix_ready=!job.previous||job.previous->priority_remaining.load(std::memory_order_acquire)==0;
      bool coefficient_done=job.completed.load(std::memory_order_acquire)==job.end-job.first;
      bool error=w.stage_error.load(std::memory_order_acquire)!=0;
      if(worker<reserve) {
        if(prefix_ready&&!error&&w.shared_coefficient_chunk(job,worker)) continue;
        // Reserved lanes keep the coefficient wavefront alive rather than
        // becoming trapped in a long replay tile on a transient ready gap.
        if((coefficient_done||error||w.coefficient_team.size()==1)&&job.previous&&shared_replay_tile(*job.previous)) continue;
      } else {
        if(job.previous&&shared_replay_tile(*job.previous)) continue;
        // Old replay workers can now borrow ready coefficient chunks. The
        // baseline parks these workers until the next panel is published.
        if(prefix_ready&&!error&&w.shared_coefficient_chunk(job,worker)) continue;
      }
      if((coefficient_done||error)&&(!job.previous||job.previous->next_tile.load(std::memory_order_relaxed)>=job.previous->last_tile)) break;
      _mm_pause();
    }
  }
  int reduction_shared() {
    double t0=cg_now(),work=0,lists=0,mark=0;
    for(auto& c:counters)c.value=Stats{};
    coefficient_team.active(true);
    struct Guard { TaskTeam& t;~Guard(){t.active(false);} } guard{coefficient_team};
    ReplayJob job;bool pending=false;
    for(int first=0;first<n;first+=panel) {
      int end=std::min(n,first+panel);
      if(first)records.swap(spare_records);
      for(int j=first;j<end;++j) {
        progress[j].value.store(-1,std::memory_order_relaxed);
        shared_columns[j-first].next_row.store(j+1,std::memory_order_relaxed);
        shared_columns[j-first].owned.store(false,std::memory_order_relaxed);
        plain_begin[j]=j+1;
      }
      stage_error.store(0,std::memory_order_release);
      SharedJob phase{this,first,end,pending?&job:nullptr};
      mark=cg_now();coefficient_team.run(shared_callback,&phase);work+=cg_now()-mark;
      // All old tile/RHS callbacks and all current coefficient chunks joined.
      // Metadata/packed storage and job pointers can now be changed safely.
      pending=false;
      if(stage_error.load())return stage_error.load();
      mark=cg_now();
      constexpr int R=sizeof(T)==4?CG_R32:CG_R64;
      prepare_replay_panel(first,end);
      lists+=cg_now()-mark;
      job.ws=this;job.first=first;job.end=end;job.rec=records.data();
      job.last_tile=(n+15)/16;job.next_tile.store(end/16);
      job.priority_end=(std::min(n,end+panel)+15)/16;
      job.priority_remaining.store(job.priority_end-end/16);
      pending=true;
    }
    mark=cg_now();if(pending)coefficient_team.run(replay_callback,&job);work+=cg_now()-mark;
    if constexpr(CG_PROFILE)std::fprintf(stderr,"PROFILE shared_reduce bits=%zu n=%d wall=%.9g work=%.9g lists=%.9g rows=%d reserved=%d\n",sizeof(T)*8,n,cg_now()-t0,work,lists,CG_SCHED_ROWS,CG_SCHED_RESERVED);
    for(const auto&c:counters){stats.active+=c.value.active;stats.exchange+=c.value.exchange;stats.maintenance+=c.value.maintenance;}
    return 0;
  }

  int reduction() {
    if constexpr(CG_SCHEDULE==2)return reduction_shared();
    double gen=0,pri=0,join=0,lists=0,t0=cg_now(),mark=0;
    for(auto& c:counters) c.value=Stats{};
    coefficient_team.active(true); replay_team.active(true);
    struct Guard { TaskTeam& c; TaskTeam& r; ~Guard() { c.active(false); r.active(false); } } guard{coefficient_team,replay_team};
    ReplayJob job;
    bool pending=false;
    for(int first=0;first<n;first+=panel) {
      int end=std::min(n,first+panel);
      mark=cg_now();
      if(pending) while(job.priority_remaining.load(std::memory_order_acquire)) _mm_pause();
      pri+=cg_now()-mark;
      if(first) records.swap(spare_records);
      for(int j=first;j<end;++j) progress[j].value.store(-1,std::memory_order_relaxed);
      stage_error.store(0,std::memory_order_release);
      CoefficientJob coefficient{this,first,end,pending?&job:nullptr};
      mark=cg_now();
      if constexpr(CG_GANG) coefficient_team.run(coefficient_callback,&coefficient);
      else if constexpr(CG_WIDE) { if(flags&(32|256)) coefficient_team.run(coefficient_callback,&coefficient);else rank_panel(first,end); }
      else if constexpr(CG_COLUMN) coefficient_team.run(coefficient_callback,&coefficient);
      else if constexpr(sizeof(T)==4) { if(flags&(32|256)) coefficient_team.run(coefficient_callback,&coefficient); else rank_panel(first,end); } else coefficient_team.run(coefficient_callback,&coefficient);
      gen+=cg_now()-mark; mark=cg_now();
      if(pending) { if constexpr(CG_RECRUIT) coefficient_team.run(replay_help,&job); else if constexpr(CG_HELP) replay_callback(&job,replay_team.size()-1); replay_team.join(); pending=false; }
      join+=cg_now()-mark; mark=cg_now();
      if(stage_error.load()) return stage_error.load();
      constexpr int R=sizeof(T)==4?CG_R32:CG_R64;
      prepare_replay_panel(first,end);
      lists+=cg_now()-mark;
      job.ws=this; job.first=first; job.end=end; job.rec=records.data();
      job.last_tile=(n+15)/16; job.next_tile.store(end/16);
      job.priority_end=(std::min(n,end+panel)+15)/16;
      job.priority_remaining.store(job.priority_end-end/16);
      if constexpr(CG_GANG) coefficient_team.run(replay_callback,&job);
      else if(n-end>=64&&replay_team.size()>1) {
        replay_team.start(replay_callback,&job); pending=true;
      } else {
        // The main participant performs RHS when this team has no worker zero.
        if(replay_team.size()==1) replay_callback(&job,0);
        else replay_team.run(replay_callback,&job);
      }
    }
    if(pending) replay_team.join();
    if constexpr(CG_PROFILE) std::fprintf(stderr,"PROFILE reduce bits=%zu n=%d wall=%.9g gen=%.9g priority=%.9g join=%.9g lists=%.9g\n",sizeof(T)*8,n,cg_now()-t0,gen,pri,join,lists);
    for(const auto& c:counters) {
      stats.active+=c.value.active; stats.exchange+=c.value.exchange;
      stats.maintenance+=c.value.maintenance;
    }
    return 0;
  }


  bool scan_column(const T* a,T& maxval){
    int i=0;
    if constexpr(sizeof(T)==4){__m512 m=_mm512_set1_ps(maxval),sign=_mm512_set1_ps(-0.0f),bound=_mm512_set1_ps(std::numeric_limits<float>::max());for(;i+16<=n;i+=16){__m512 v=_mm512_castsi512_ps(_mm512_andnot_si512(_mm512_castps_si512(sign),_mm512_castps_si512(_mm512_loadu_ps(a+i))));if(_mm512_cmp_ps_mask(v,bound,_CMP_LE_OQ)!=0xffff)return false;m=_mm512_max_ps(m,v);}maxval=_mm512_reduce_max_ps(m);}
    else{__m512d m=_mm512_set1_pd(maxval),sign=_mm512_set1_pd(-0.0),bound=_mm512_set1_pd(std::numeric_limits<double>::max());for(;i+8<=n;i+=8){__m512d v=_mm512_castsi512_pd(_mm512_andnot_si512(_mm512_castpd_si512(sign),_mm512_castpd_si512(_mm512_loadu_pd(a+i))));if(_mm512_cmp_pd_mask(v,bound,_CMP_LE_OQ)!=0xff)return false;m=_mm512_max_pd(m,v);}maxval=_mm512_reduce_max_pd(m);}
    for(;i<n;++i){if(!std::isfinite(a[i]))return false;maxval=std::max(maxval,std::abs(a[i]));}return true;
  }
  void score_streams(const T* a,T* streams){
    int i=0;
    if constexpr(sizeof(T)==4){__m512 sum=_mm512_setzero_ps();for(;i+16<=n;i+=16){__m512 v=_mm512_loadu_ps(a+i);sum=_mm512_fmadd_ps(v,v,sum);}_mm512_storeu_ps(streams,sum);}
    else{__m512d sum0=_mm512_setzero_pd(),sum1=_mm512_setzero_pd();for(;i+16<=n;i+=16){__m512d v0=_mm512_loadu_pd(a+i),v1=_mm512_loadu_pd(a+i+8);sum0=_mm512_fmadd_pd(v0,v0,sum0);sum1=_mm512_fmadd_pd(v1,v1,sum1);}_mm512_storeu_pd(streams,sum0);_mm512_storeu_pd(streams+8,sum1);}
    for(;i<n;++i)streams[i%16]=std::fma(a[i],a[i],streams[i%16]);
  }
  void import_tile(int tile,int inld,const T* A){
    int first=16*tile,last=std::min(n,first+16),i=0;
    for(;i+4<=n;i+=4){int j=first;
      for(;j+4<=last;j+=4){
        if constexpr(sizeof(T)==4){__m128 a=_mm_loadu_ps(A+size_t(order[j])*inld+i),b=_mm_loadu_ps(A+size_t(order[j+1])*inld+i),c=_mm_loadu_ps(A+size_t(order[j+2])*inld+i),d=_mm_loadu_ps(A+size_t(order[j+3])*inld+i);_MM_TRANSPOSE4_PS(a,b,c,d);_mm_storeu_ps(row(i,j),a);_mm_storeu_ps(row(i+1,j),b);_mm_storeu_ps(row(i+2,j),c);_mm_storeu_ps(row(i+3,j),d);}
        else{__m256d a=_mm256_loadu_pd(A+size_t(order[j])*inld+i),b=_mm256_loadu_pd(A+size_t(order[j+1])*inld+i),c=_mm256_loadu_pd(A+size_t(order[j+2])*inld+i),d=_mm256_loadu_pd(A+size_t(order[j+3])*inld+i);__m256d ab0=_mm256_unpacklo_pd(a,b),ab1=_mm256_unpackhi_pd(a,b),cd0=_mm256_unpacklo_pd(c,d),cd1=_mm256_unpackhi_pd(c,d);_mm256_storeu_pd(row(i,j),_mm256_permute2f128_pd(ab0,cd0,0x20));_mm256_storeu_pd(row(i+1,j),_mm256_permute2f128_pd(ab1,cd1,0x20));_mm256_storeu_pd(row(i+2,j),_mm256_permute2f128_pd(ab0,cd0,0x31));_mm256_storeu_pd(row(i+3,j),_mm256_permute2f128_pd(ab1,cd1,0x31));}
      }
      for(;j<last;++j)for(int r=0;r<4;++r)at(i+r,j)=A[size_t(order[j])*inld+i+r];
    }
    for(;i<n;++i)for(int j=first;j<last;++j)at(i,j)=A[size_t(order[j])*inld+i];
  }


  // Initial input phases use the existing disjoint coefficient/replay teams.
  // Counter values stay in [0,total]; no duplicate or out-of-range owner.
  static int claim_input_task(std::atomic<int>& next,int total) {
    int task=next.load(std::memory_order_relaxed);
    while(task<total) {
      if(next.compare_exchange_weak(task,task+1,std::memory_order_relaxed,
                                  std::memory_order_relaxed)) return task;
    }
    return total;
  }
  struct InputScoreJob {
    Workspace* ws; const T* A; UInt<T>* keys;
    int inld,scale,cut,total;
    std::atomic<int> next{0};
  };
  struct InputImportJob {
    Workspace* ws; const T* A;
    int inld,scale,total; bool band;
    std::atomic<int> next{0};
  };
  static_assert(sizeof(InputScoreJob)<=64 && sizeof(InputImportJob)<=64,
                "input dispatch must remain a tiny stack context");

  // Verbatim original score-loop body. Each call owns only keys[j]; streams
  // and every FMA/balanced-sum intermediate remain private to that column.
  void score_input_column(int j,int inld,const T* A,int scale,int cut,UInt<T>* keys) {
        T streams[16]={};
        if(CG_SCORE&&scale==0)score_streams(A+size_t(j)*inld,streams);
        else for(int i=0;i<n;++i) { T a=encode(A[i+size_t(j)*inld],scale); streams[i%16]=std::fma(a,a,streams[i%16]); }
        for(int width=8;width;width/=2) for(int k=0;k<width;++k) streams[k]=streams[2*k]+streams[2*k+1];
        T value=std::isnan(streams[0])?std::numeric_limits<T>::infinity():streams[0];
        keys[j]=std::bit_cast<UInt<T>>(value)&~((UInt<T>(1)<<cut)-1);
      }
  // Verbatim original whole-tile body, including every ordered Haar stride.
  void import_input_tile(int tile,int inld,const T* A,int scale,bool band) {
      if(CG_PACK&&scale==0)import_tile(tile,inld,A);
      else for(int j=tile*16;j<std::min(n,tile*16+16);++j)
        for(int i=0;i<n;++i) at(i,j)=encode(A[i+size_t(order[j])*inld],scale);
      if(false/*Haar preprocessing removed*/) for(int stride=1;stride<=n/2;stride*=2)
        for(int i=0;i+2*stride<=n;i+=2*stride) for(int j=tile*16;j<std::min(n,tile*16+16);++j) {
          T a=at(i,j),v=at(i+stride,j); at(i,j)=a+v; at(i+stride,j)=a-v;
        }
    }
  void run_input_phase(void (*callback)(void*,int),void* context) {
    struct JoinStartedTeams {
      TaskTeam& coefficient; TaskTeam& replay;
      bool coefficient_started=false,replay_started=false;
      ~JoinStartedTeams() {
        if(coefficient_started) coefficient.join();
        if(replay_started) replay.join();
      }
    } joined{coefficient_team,replay_team};
    replay_team.start(callback,context); joined.replay_started=true;
    // This is TaskTeam::run's start/caller/join sequence, with an unwind
    // guard already owning both started teams before the caller can run.
    coefficient_team.start(callback,context); joined.coefficient_started=true;
    callback(context,coefficient_team.size()-1);
    coefficient_team.join(); joined.coefficient_started=false;
    replay_team.join(); joined.replay_started=false;
  }
  static void input_score_callback(void* raw,int) {
    auto& job=*static_cast<InputScoreJob*>(raw);
    for(;;) {
      const int j=claim_input_task(job.next,job.total);
      if(j>=job.total) break;
      job.ws->score_input_column(j,job.inld,job.A,job.scale,job.cut,job.keys);
    }
  }
  static void input_import_callback(void* raw,int) {
    auto& job=*static_cast<InputImportJob*>(raw);
    for(;;) {
      const int tile=claim_input_task(job.next,job.total);
      if(tile>=job.total) break;
      job.ws->import_input_tile(tile,job.inld,job.A,job.scale,job.band);
    }
  }



  // Copies existing words only. A slab contains at most sixteen columns;
  // every destination column has stride n and contiguous source-row order.
  // Packing occurs after factorization, inside solve(), before any use of it.
  void bs_pack_slab(int first,int end) {
    int i=0,width=end-first;
    for(;i+4<=end;i+=4) {
      int c=0;
      for(;c+4<=width;c+=4) {
        if constexpr(sizeof(T)==4) {
          __m128 a=_mm_loadu_ps(row(i,first+c)),b=_mm_loadu_ps(row(i+1,first+c));
          __m128 d=_mm_loadu_ps(row(i+2,first+c)),e=_mm_loadu_ps(row(i+3,first+c));
          _MM_TRANSPOSE4_PS(a,b,d,e);
          _mm_storeu_ps(bs_slab.data()+size_t(c)*n+i,a);
          _mm_storeu_ps(bs_slab.data()+size_t(c+1)*n+i,b);
          _mm_storeu_ps(bs_slab.data()+size_t(c+2)*n+i,d);
          _mm_storeu_ps(bs_slab.data()+size_t(c+3)*n+i,e);
        } else {
          __m256d a=_mm256_loadu_pd(row(i,first+c)),b=_mm256_loadu_pd(row(i+1,first+c));
          __m256d d=_mm256_loadu_pd(row(i+2,first+c)),e=_mm256_loadu_pd(row(i+3,first+c));
          __m256d ab0=_mm256_unpacklo_pd(a,b),ab1=_mm256_unpackhi_pd(a,b);
          __m256d de0=_mm256_unpacklo_pd(d,e),de1=_mm256_unpackhi_pd(d,e);
          _mm256_storeu_pd(bs_slab.data()+size_t(c)*n+i,_mm256_permute2f128_pd(ab0,de0,0x20));
          _mm256_storeu_pd(bs_slab.data()+size_t(c+1)*n+i,_mm256_permute2f128_pd(ab1,de1,0x20));
          _mm256_storeu_pd(bs_slab.data()+size_t(c+2)*n+i,_mm256_permute2f128_pd(ab0,de0,0x31));
          _mm256_storeu_pd(bs_slab.data()+size_t(c+3)*n+i,_mm256_permute2f128_pd(ab1,de1,0x31));
        }
      }
      for(;c<width;++c) for(int k=0;k<4;++k)
        bs_slab[size_t(c)*n+i+k]=at(i+k,first+c);
    }
    for(;i<end;++i) for(int c=0;c<width;++c)
      bs_slab[size_t(c)*n+i]=at(i,first+c);
  }

  // Explicit scalar ablation and diagnostic fallback: do not let GCC
  // auto-vectorize this into a second, unidentified SIMD implementation.
  __attribute__((noinline,optimize("no-tree-vectorize")))
  void bs_update_scalar(T alpha,const T* col,int first,int last) {
    for(int i=first;i<last;++i) if(col[i]!=0) {
      auto out=addproduct(alpha,col[i],Pair<T>{bs_high[i],bs_low[i]});
      bs_high[i]=out.h;bs_low[i]=out.l;
    }
  }
  __attribute__((noinline,optimize("no-tree-vectorize")))
  void bs_update_tiled_scalar(T alpha,int j) {
    for(int i=0;i<j;++i) if(at(i,j)!=0) {
      auto out=addproduct(alpha,at(i,j),Pair<T>{bs_high[i],bs_low[i]});
      bs_high[i]=out.h;bs_low[i]=out.l;
    }
  }

  template<int Bits> void bs_update_vector(T alpha,const T* col,int last,int first=0) {
    using O=CGBacksolveOps<T,Bits>;using V=typename O::V;
    if(!std::isfinite(alpha)){bs_update_scalar(alpha,col,first,last);return;}
    const V a=O::set(alpha);
    int i=first;
    for(;i+O::width<=last;i+=O::width) {
      V w=O::load(col+i);auto active=O::nonzero(w);
      if(!O::bits(active))continue;
      V h=O::load(bs_high.data()+i),l=O::load(bs_low.data()+i);
      auto finite=O::and_(O::finite(w),O::and_(O::finite(h),O::finite(l)));
      if(O::bits(finite)!=O::all){bs_update_scalar(alpha,col,i,i+O::width);continue;}
      auto fast=[](V x,V y) {
        V sum=O::add(x,y);auto first=O::ge(O::abs(x),O::abs(y));
        V big=O::select(first,x,y),small=O::select(first,y,x);
        return std::pair<V,V>{sum,O::sub(small,O::sub(sum,big))};
      };
      // The literal scalar Product + FastSum + ((pe+se)+low) + FastSum.
      V p=O::mul(a,w),pe=O::fma(a,w,O::neg(p));
      auto sum=fast(h,p);V errors=O::add(pe,sum.second),correction=O::add(errors,l);
      auto out=fast(sum.first,correction);
      if(O::bits(O::and_(O::finite(out.first),O::finite(out.second)))!=O::all) {
        // No vector output has been stored. Re-evaluate the original scalar
        // graph for the whole diagnostic chunk, retaining its NaN behavior.
        bs_update_scalar(alpha,col,i,i+O::width);continue;
      }
      // Unlike the repo's all-zero-group rule, retain each zero lane's exact
      // old high/low bits. In particular, do not normalize signed-zero lanes.
      O::store_mask(bs_high.data()+i,h,out.first,active);
      O::store_mask(bs_low.data()+i,l,out.second,active);
    }
    bs_update_scalar(alpha,col,i,last);
  }

  struct BackBlockJob {
    Workspace* ws; const T* factor; int ld,first,end;const T* alphas;
    std::atomic<int> next{0};
  };
  static void backblock_callback(void* raw,int) {
    auto& job=*static_cast<BackBlockJob*>(raw);auto& w=*job.ws;
    for(;;) {
      int begin=job.next.fetch_add(CG_BS_BLOCK_ROWS,std::memory_order_relaxed);
      if(begin>=job.first)break;
      int last=std::min(job.first,begin+CG_BS_BLOCK_ROWS);
      for(int j=job.end-1;j>=job.first;--j) {
        const T* col=job.factor?job.factor+size_t(j)*job.ld:w.bs_slab.data()+size_t(j-job.first)*w.n;
        if constexpr(CG_BS_VECTOR)w.template bs_update_vector<CG_BS_VECTOR>(job.alphas[j-job.first],col,last,begin);
        else w.bs_update_scalar(job.alphas[j-job.first],col,begin,last);
      }
    }
  }
  void backsolve_blocked(const T* factor,int ld) {
    for(int i=0;i<n;++i){bs_high[i]=rhs[i].h;bs_low[i]=rhs[i].l;}
    for(int cursor=n;cursor;) {
      const int first=((cursor-1)/16)*16;
      if(!factor)bs_pack_slab(first,cursor);
      T alphas[16];
      // Internal pivots need only internal rows. External earlier rows do not
      // feed these quotients, so postpone their same descending-j gate list.
      for(int j=cursor-1;j>=first;--j) {
        const T* col=factor?factor+size_t(j)*ld:bs_slab.data()+size_t(j-first)*n;
        T y=cq(Pair<T>{col[j],low[j]},Pair<T>{bs_high[j],bs_low[j]});score[j]=y;alphas[j-first]=-y;
        if constexpr(CG_BS_VECTOR)bs_update_vector<CG_BS_VECTOR>(alphas[j-first],col,j,first);
        else bs_update_scalar(alphas[j-first],col,first,j);
      }
      BackBlockJob job{this,factor,ld,first,cursor,alphas};
      if constexpr(CG_BS_BLOCK==2) {
        if(first>=CG_BS_BLOCK_MIN_ROWS) {
          replay_team.start(backblock_callback,&job);
          coefficient_team.run(backblock_callback,&job);
          replay_team.join();
        } else backblock_callback(&job,0);
      } else backblock_callback(&job,0);
      cursor=first;
    }
    for(int i=0;i<n;++i)rhs[i]={bs_high[i],bs_low[i]};
  }

  uint64_t adaptive_backsolve_limit() const noexcept {
    // Public workspace orders are positive and <=100000, so this product
    // is far below UINT64_MAX. Divide only exact integer work counters.
    const uint64_t order=uint64_t(n);
    return (order*(order-1)/2)/uint64_t(CG_BS_ADAPTIVE_DENSITY_DEN);
  }
  bool adaptive_serial_backsolve_selected() const noexcept {
    return n>=CG_BS_ADAPTIVE_MIN_N && stats.active<=adaptive_backsolve_limit();
  }
  void backsolve_soa(const T* factor,int ld) {
    if constexpr(CG_BS_BLOCK==1 || CG_BS_BLOCK==2){backsolve_blocked(factor,ld);return;}
    if constexpr(CG_BS_BLOCK==3) {
      // Coefficient reduction has joined and accumulated Stats. Each branch
      // retains its existing per-row descending-pivot compensated graph.
      if(adaptive_serial_backsolve_selected()){backsolve_blocked(factor,ld);return;}
    }
    for(int i=0;i<n;++i){bs_high[i]=rhs[i].h;bs_low[i]=rhs[i].l;}
    for(int cursor=n;cursor;) {
      int first=((cursor-1)/16)*16;
      if constexpr(CG_BS_PACK)if(!factor)bs_pack_slab(first,cursor);
      for(int j=cursor-1;j>=first;--j) {
        const T* col=factor?factor+size_t(j)*ld:nullptr;
        if constexpr(CG_BS_PACK)if(!col)col=bs_slab.data()+size_t(j-first)*n;
        T diagonal=col?col[j]:at(j,j);
        T y=cq(Pair<T>{diagonal,low[j]},Pair<T>{bs_high[j],bs_low[j]});score[j]=y;
        T alpha=-y;
        if(col) {
          if constexpr(CG_BS_VECTOR)bs_update_vector<CG_BS_VECTOR>(alpha,col,j);
          else bs_update_scalar(alpha,col,0,j);
        } else bs_update_tiled_scalar(alpha,j);
      }
      cursor=first;
    }
    // Preserve the post-solve workspace RHS as well as the public solution.
    for(int i=0;i<n;++i)rhs[i]={bs_high[i],bs_low[i]};
  }

  int solve(int inld,const T* A,const T* b,int outld,T* out,T* x) {
    const double rb_start=csg_rebench_now();
    if constexpr(CG_PATH_AUDIT) rebench_stage=1;
    if constexpr(CG_REBENCH_PROFILE) for(double& v:rebench_seconds)v=0;
    CGCallerPin caller_pin(coefficient_team.size()-1);
    double p0=cg_now(),p1=0,p2=0,p3=0;
    stats=Stats{}; kind=0;
    bool upper=true,band=n>=32;
    T maxval=0;
    for(int j=0;j<n;++j) {
      if constexpr(CG_SCAN){if(!upper&&!band){if(!scan_column(A+size_t(j)*inld,maxval))return -3;continue;}}
      for(int i=0;i<n;++i) {
      T a=A[i+size_t(j)*inld];
      if(!std::isfinite(a)) return -3;
      maxval=std::max(maxval,std::abs(a));
      if(i>j&&a!=0) upper=false;
      if(i>j+n/4&&a!=0) band=false;
    }}
    for(int i=0;i<n;++i) {
      if(!std::isfinite(b[i])) return -3;
      maxval=std::max(maxval,std::abs(b[i]));
    }
    band=band&&!upper;
    int E=maxval==0?0:std::ilogb(maxval), limit=sizeof(T)==4?16:128;
    int scale=(E>limit||E< -limit)?-E:0; stats.shift=scale;
    // Validate every input that will be used, independent of advisory score overflow.
    auto exact=[&](T a) { T y=encode(a,scale); return std::isfinite(y)&&encode(y,-scale)==a; };
    if(scale) {
      for(int j=0;j<n;++j) for(int i=0;i<n;++i) if(!exact(A[i+size_t(j)*inld])) return -3;
      for(int i=0;i<n;++i) if(!exact(b[i])) return -3;
    }
    std::iota(order.begin(),order.end(),0);
    rebench_mark(2);
    const double rb_scan=csg_rebench_now();
    p1=cg_now();
    if(!upper&&!band&&!(flags&4)) {
      int ceiln=(n+15)/16+4, r=std::bit_width(unsigned(ceiln-1));
      int p=std::numeric_limits<T>::digits, cut=std::min(p-1,r+std::max(0,p-24));
      std::vector<UInt<T>> keys(n);
      if constexpr(CG_PARALLEL_SCORE) {
        InputScoreJob input{this,A,keys.data(),inld,scale,cut,n};
        // Both teams are idle at this synchronous phase. The coefficient
        // start/caller/join sequence includes the sole caller exactly once.
        run_input_phase(input_score_callback,&input);
        // Both joins precede sorting, vector destruction and context reuse.
      } else {
      for(int j=0;j<n;++j) {
        T streams[16]={};
        if(CG_SCORE&&scale==0)score_streams(A+size_t(j)*inld,streams);
        else for(int i=0;i<n;++i) { T a=encode(A[i+size_t(j)*inld],scale); streams[i%16]=std::fma(a,a,streams[i%16]); }
        for(int width=8;width;width/=2) for(int k=0;k<width;++k) streams[k]=streams[2*k]+streams[2*k+1];
        T value=std::isnan(streams[0])?std::numeric_limits<T>::infinity():streams[0];
        keys[j]=std::bit_cast<UInt<T>>(value)&~((UInt<T>(1)<<cut)-1);
      }
      }
      std::sort(order.begin(),order.end(),[&](int a,int b) { return keys[a]==keys[b]?a<b:keys[a]<keys[b]; });
    }
    rebench_mark(4);
    const double rb_score=csg_rebench_now();
    p2=cg_now();
    if constexpr(CG_PARALLEL_IMPORT) {
      InputImportJob input{this,A,inld,scale,(n+15)/16,band};
      // Sorting has joined/completed. One owner imports all active rows and
      // performs all Haar steps in one complete 16-column destination tile.
      run_input_phase(input_import_callback,&input);
      // Both teams finish before RHS initialization or coefficient reduction.
    } else {
    for(int tile=0;tile<(n+15)/16;++tile) {
      if(CG_PACK&&scale==0)import_tile(tile,inld,A);
      else for(int j=tile*16;j<std::min(n,tile*16+16);++j)
        for(int i=0;i<n;++i) at(i,j)=encode(A[i+size_t(order[j])*inld],scale);
      if(false/*Haar preprocessing removed*/) for(int stride=1;stride<=n/2;stride*=2)
        for(int i=0;i+2*stride<=n;i+=2*stride) for(int j=tile*16;j<std::min(n,tile*16+16);++j) {
          T a=at(i,j),v=at(i+stride,j); at(i,j)=a+v; at(i+stride,j)=a-v;
        }
    }
    }
    rebench_mark(8);
    const double rb_import=csg_rebench_now();
    for(int i=0;i<n;++i) { rhs[i]={encode(b[i],scale),0}; weight[i]=1; low[i]=0; }
    rebench_mark(16);
    const double rb_reset=csg_rebench_now();
    if(false/*Haar preprocessing removed*/) for(int stride=1;stride<=n/2;stride*=2) for(int i=0;i+2*stride<=n;i+=2*stride) {
      int k=i+stride; auto a=rhs[i],v=rhs[k];
      if(flags&16) { rhs[i]={a.h+v.h,0}; rhs[k]={a.h-v.h,0}; }
      else { rhs[i]=correct(T(1),v,a); rhs[k]=correct(T(-1),v,a); }
      T f=T(2)*weight[i]; weight[i]=weight[k]=f; ++stats.haar;
    }
    rebench_mark(32);
    const double rb_prepared=csg_rebench_now();
    p3=cg_now();
    if(!upper) { int info=reduction(); if(info) return info; }
    rebench_mark(64);
    const double rb_reduced=csg_rebench_now();
    double p4=cg_now();
    for(int i=0;i<n;++i) { rhs[i]=fastsum(rhs[i].h,rhs[i].l); if(at(i,i)==0) return i+1; }
    if(out) for(int j=0;j<n;++j) {
      for(int i=0;i<=j;++i) out[i+size_t(j)*outld]=at(i,j);
      std::fill(out+size_t(j)*outld+j+1,out+size_t(j)*outld+n,T(0));
    }
    auto factor_at=[&](int i,int j) -> T { return out?out[i+size_t(j)*outld]:at(i,j); };
    if(n==1) { T sum=rhs[0].h+rhs[0].l; x[0]=sum/factor_at(0,0); }
    else if(CG_BACKSOLVE&&!(flags&64))backsolve_soa(out,outld);
    else for(int j=n-1;j>=0;--j) {
      T y=(flags&64)?rhs[j].h/factor_at(j,j):cq(Pair<T>{factor_at(j,j),low[j]},rhs[j]); score[j]=y;
      for(int i=0;i<j;++i) if(factor_at(i,j)!=0) {
        if(flags&64) rhs[i]={std::fma(-y,factor_at(i,j),rhs[i].h),0};
        else rhs[i]=addproduct(-y,factor_at(i,j),rhs[i]);
      }
    }
    if(n>1) for(int j=0;j<n;++j) x[order[j]]=score[j];
    for(int i=0;i<n;++i) if(!std::isfinite(x[i])) return -2;
    rebench_mark(128);
    if constexpr(CG_REBENCH_PROFILE) {
      const double accepted=csg_rebench_now();
      rebench_seconds[0]=rb_scan-rb_start;
      rebench_seconds[1]=rb_score-rb_scan;
      rebench_seconds[2]=rb_import-rb_score;
      rebench_seconds[3]=rb_reset-rb_import;
      rebench_seconds[4]=rb_prepared-rb_reset;
      rebench_seconds[5]=rb_reduced-rb_prepared;
      rebench_seconds[6]=accepted-rb_reduced;
      rebench_seconds[7]=accepted-rb_start;
    }
    if constexpr(CG_PROFILE) std::fprintf(stderr,"PROFILE solve bits=%zu n=%d scan=%.9g score=%.9g pack=%.9g reduce=%.9g terminal=%.9g wall=%.9g\n",sizeof(T)*8,n,p1-p0,p2-p1,p3-p2,p4-p3,cg_now()-p4,cg_now()-p0);
    return 0;
  }
};

struct Handle { int n,bits; void* data; };
// Internal execution-panel experiment; all buffers receive effective size.
static int cg_combo_panel(int n,int requested) {
  return requested==16 && n>=CG_COMBO_MIN_N ? CG_COMBO_PANEL : requested;
}
extern "C" {

// Metadata/audit calls are used outside every complete-solve timer.
int csg_rebench_general_only() { return 1; }

// Observation only: call outside solve timing; no page touch or allocation.
int csg_rebench_max_threads() { return 64; }
int csg_rebench_storage_ranges(void* raw,uintptr_t* addresses,size_t* sizes,int count) {
  auto* h=static_cast<Handle*>(raw); if(!h) return -1;
  return h->bits==32?static_cast<Workspace<float>*>(h->data)->rebench_storage_ranges(addresses,sizes,count):static_cast<Workspace<double>*>(h->data)->rebench_storage_ranges(addresses,sizes,count);
}

int csg_rebench_path_audit_enabled() { return CG_PATH_AUDIT; }
int csg_rebench_profile_enabled() { return CG_REBENCH_PROFILE; }
uint64_t csg_rebench_last_stage(void* raw) {
  auto* h=static_cast<Handle*>(raw); if(!h) return 0;
  return h->bits==32?static_cast<Workspace<float>*>(h->data)->rebench_stage:static_cast<Workspace<double>*>(h->data)->rebench_stage;
}
int csg_rebench_last_profile(void* raw,double* seconds,int count) {
  auto* h=static_cast<Handle*>(raw); if(!h||!seconds||count<8||!CG_REBENCH_PROFILE) return -1;
  const double* values=h->bits==32?static_cast<Workspace<float>*>(h->data)->rebench_seconds:static_cast<Workspace<double>*>(h->data)->rebench_seconds;
  for(int i=0;i<8;++i) seconds[i]=values[i]; return 8;
}

void* hh_workspace_create(int n,int bits,int panel,int configuration) {
  int requested=configuration&255; if(!requested) requested=8;
  if(requested<1||requested>64) return nullptr;
  audit_parking=bool(configuration&256);
  if(n<=0||n>100000||panel<=0||(bits!=32&&bits!=64)) return nullptr;
  try { return new Handle{n,bits,bits==32?static_cast<void*>(new Workspace<float>(n,cg_combo_panel(n,panel),requested)):
                                        static_cast<void*>(new Workspace<double>(n,cg_combo_panel(n,panel),requested))}; }
  catch(...) { return nullptr; }
}
void qrh_workspace_destroy(void* raw) {
  if(!raw) return; auto* h=static_cast<Handle*>(raw);
  if(h->bits==32) delete static_cast<Workspace<float>*>(h->data);
  else delete static_cast<Workspace<double>*>(h->data); delete h;
}
size_t qrh_workspace_bytes(void* raw) {
  auto* h=static_cast<Handle*>(raw); if(!h) return 0;
  return sizeof(Handle)+(h->bits==32?static_cast<Workspace<float>*>(h->data)->bytes():
                                   static_cast<Workspace<double>*>(h->data)->bytes());
}
int gqr_resident_participants(void* raw) {
  auto* h=static_cast<Handle*>(raw); if(!h) return 0;
  if(h->bits==32) { auto* w=static_cast<Workspace<float>*>(h->data); return w->coefficient_team.size()+w->replay_team.size()-1; }
  auto* w=static_cast<Workspace<double>*>(h->data); return w->coefficient_team.size()+w->replay_team.size()-1;
}
void gqr_configure(void* raw,int threads,int flags) {
  auto* h=static_cast<Handle*>(raw); if(!h) return;
  if(h->bits==32) { auto* w=static_cast<Workspace<float>*>(h->data); w->flags=flags; }
  else { auto* w=static_cast<Workspace<double>*>(h->data); w->flags=flags; }
}
#define ABI(T,BITS) \
int hh_solve_copy_f##BITS(int n,int inld,const T* a,const T* b,int outld,T* out,T* x,void* raw) { \
  auto* h=static_cast<Handle*>(raw); \
  if(!h||h->bits!=BITS||h->n!=n||!a||!b||!out||!x||inld<n||outld<n) return -1; \
  return static_cast<Workspace<T>*>(h->data)->solve(inld,a,b,outld,out,x); } \
int hh_solve_only_f##BITS(int n,int inld,const T* a,const T* b,T* x,void* raw) { \
  auto* h=static_cast<Handle*>(raw); \
  if(!h||h->bits!=BITS||h->n!=n||!a||!b||!x||inld<n) return -1; \
  return static_cast<Workspace<T>*>(h->data)->solve(inld,a,b,0,nullptr,x); } \
int qrh_solve_f##BITS(int n,int ld,T* a,T* b,void* w) { \
  return hh_solve_copy_f##BITS(n,ld,a,b,ld,a,b,w); } \
const T* gqr_structural_diagonal_low_f##BITS(void* raw) { \
  auto* h=static_cast<Handle*>(raw); if(!h||h->bits!=BITS) return nullptr; \
  auto* w=static_cast<Workspace<T>*>(h->data); return w->kind?w->low.data():nullptr; } \
T gqr_encode_f##BITS(T x,int shift) { return encode(x,shift); }
ABI(float,32)
ABI(double,64)
#undef ABI
const int* hh_column_order(void* raw) {
  auto* h=static_cast<Handle*>(raw); if(!h) return nullptr;
  return h->bits==32?static_cast<Workspace<float>*>(h->data)->order.data():static_cast<Workspace<double>*>(h->data)->order.data();
}
int gqr_factor_kind(void* raw) {
  auto* h=static_cast<Handle*>(raw); if(!h) return -1;
  return h->bits==32?static_cast<Workspace<float>*>(h->data)->kind:static_cast<Workspace<double>*>(h->data)->kind;
}
Stats gqr_stats(void* raw) {
  auto* h=static_cast<Handle*>(raw);
  return h->bits==32?static_cast<Workspace<float>*>(h->data)->stats:static_cast<Workspace<double>*>(h->data)->stats;
}
}
