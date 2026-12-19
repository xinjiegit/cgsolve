#pragma once
#ifndef ACCELERATE_NEW_LAPACK
#define ACCELERATE_NEW_LAPACK
#endif
#include <Accelerate/Accelerate.h>
#include <algorithm>
#include <cstddef>
#include <cstring>
#include <vector>

// Float64 only. This header performs no thread-mode changes or allocations in
// form/apply/decode/encode. The caller must select and verify one BLAS thread.
namespace cg_basis16 {
struct Coefficients {
 std::size_t p,b,d;
 std::vector<double> data;
 Coefficients(std::size_t pivots,std::size_t victims)
  :p(pivots),b(victims),d(p+b),data(d*d,0.0){}
 double* pivot_basis(){return data.data();}
 double* victim_basis(){return data.data()+p*d+p;}
 double* enter(){return data.data()+p;}
 double* leave(){return data.data()+p*d;}
 const double* pivot_basis()const{return data.data();}
 const double* victim_basis()const{return data.data()+p*d+p;}
 const double* enter()const{return data.data()+p;}
 const double* leave()const{return data.data()+p*d;}
};
inline void copy_rows(std::size_t rows,std::size_t cols,const double*src,
                     std::size_t lds,double*dst,std::size_t ldd){
 if(src==dst&&lds==ldd)return;
 for(std::size_t i=0;i<rows;++i)std::memcpy(dst+i*ldd,src+i*lds,cols*sizeof(double));
}
// Input T=[A B;C D] has unit-lower A,D. The current production staircase stores
// top rows [B,A], selected by top_permuted; bottom rows remain [C,D]. Old bases
// are unit lower. A null old basis denotes I. All logical input/output regions
// must be disjoint. c owns four new blocks [Fp_next,E;H,Fv_next].
// Existing gate-to-T formation is outside this representation change.
template<class Api>
void form(Api&api,Coefficients&c,const double*t,std::size_t ldt,bool top_permuted,
          const double*fp,std::size_t ldp,const double*fv,std::size_t ldv){
 const auto p=c.p,b=c.b,d=c.d;
 const auto*a=t+(top_permuted?b:0);
 const auto*bb=t+(top_permuted?0:p);
 const auto*cc=t+p*ldt;
 const auto*dd=cc+p;
 auto*pn=c.pivot_basis();auto*vn=c.victim_basis();
 auto*e=c.enter();auto*h=c.leave();
 if(fp){
  copy_rows(p,p,fp,ldp,pn,d);
  api.dtrmm(CblasRowMajor,CblasLeft,CblasLower,CblasNoTrans,CblasUnit,
   int(p),int(p),1.0,a,int(ldt),pn,int(d));
 }else copy_rows(p,p,a,ldt,pn,d);
 if(fv){
  copy_rows(b,b,fv,ldv,vn,d);
  api.dtrmm(CblasRowMajor,CblasLeft,CblasLower,CblasNoTrans,CblasUnit,
   int(b),int(b),1.0,dd,int(ldt),vn,int(d));
 }else copy_rows(b,b,dd,ldt,vn,d);
 if(fv)api.dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,int(p),int(b),int(b),1.0,
  bb,int(ldt),fv,int(ldv),0.0,e,int(d));
 else copy_rows(p,b,bb,ldt,e,d);
 api.dtrsm(CblasRowMajor,CblasLeft,CblasLower,CblasNoTrans,CblasUnit,
  int(p),int(b),1.0,pn,int(d),e,int(d));
 if(fp)api.dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,int(b),int(p),int(p),1.0,
  cc,int(ldt),fp,int(ldp),0.0,h,int(d));
 else copy_rows(b,p,cc,ldt,h,d);
 api.dtrsm(CblasRowMajor,CblasLeft,CblasLower,CblasNoTrans,CblasUnit,
  int(b),int(p),1.0,vn,int(d),h,int(d));
}
// Simultaneous coordinate updates: zp'=zp+E*zv and zv'=zv+H*zp.
// Finish every read of old victim coordinates before modifying them. Old pivot
// input remains immutable until both GEMMs complete; new_p must be disjoint.
template<class Api>
void apply_split(Api&api,const Coefficients&c,std::size_t n,
                 const double*old_p,std::size_t ldp,double*victim,std::size_t ldv,
                 double*new_p,std::size_t ldo){
 if(n==0)return;
 copy_rows(c.p,n,old_p,ldp,new_p,ldo);
 api.dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,int(c.p),int(n),int(c.b),1.0,
  c.enter(),int(c.d),victim,int(ldv),1.0,new_p,int(ldo));
 api.dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,int(c.b),int(n),int(c.p),1.0,
  c.leave(),int(c.d),old_p,int(ldp),1.0,victim,int(ldv));
}
template<class Api>
void apply_packed(Api&api,const Coefficients&c,std::size_t n,const double*input,double*output){
 copy_rows(c.b,n,input+c.p*n,n,output+c.p*n,n);
 apply_split(api,c,n,input,n,output+c.p*n,n,output,n);
}
// Physical materialization/encoding barriers. basis==nullptr means identity.
template<class Api>
void decode(Api&api,std::size_t rows,std::size_t cols,const double*basis,std::size_t ldb,
            const double*coordinates,std::size_t ldi,double*physical,std::size_t ldo){
 copy_rows(rows,cols,coordinates,ldi,physical,ldo);
 if(basis&&cols)api.dtrmm(CblasRowMajor,CblasLeft,CblasLower,CblasNoTrans,CblasUnit,
  int(rows),int(cols),1.0,basis,int(ldb),physical,int(ldo));
}
template<class Api>
void encode(Api&api,std::size_t rows,std::size_t cols,const double*basis,std::size_t ldb,
            const double*physical,std::size_t ldi,double*coordinates,std::size_t ldo){
 copy_rows(rows,cols,physical,ldi,coordinates,ldo);
 if(basis&&cols)api.dtrsm(CblasRowMajor,CblasLeft,CblasLower,CblasNoTrans,CblasUnit,
  int(rows),int(cols),1.0,basis,int(ldb),coordinates,int(ldo));
}
} // namespace cg_basis16
