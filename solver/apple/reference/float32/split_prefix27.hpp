#pragma once
#include "two_sided_basis_scalar.hpp"
#include <algorithm>
#ifndef CG_SPLIT_PREFIX27_PIVOT_SCOPE
#define CG_SPLIT_PREFIX27_PIVOT_SCOPE(matrix,p,b,fp,ldp,blas) ((void)0)
#endif
#ifndef CG_SPLIT_PREFIX27_REST_SCOPE
#define CG_SPLIT_PREFIX27_REST_SCOPE(matrix,p,b,fp,ldp,fv,ldv,blas) ((void)0)
#endif
namespace cg_split_prefix27 {
template<class T>inline void right_lower(T*dst,std::size_t rows,std::size_t cols,std::size_t ld,const T*f,std::size_t ldf){
 if(!f)return;
 for(std::size_t r=0;r<rows;++r)for(std::size_t c=0;c<cols;++c){
  T z=dst[r*ld+c];for(auto k=c+1;k<cols;++k)z=std::fma(dst[r*ld+k],f[k*ldf+c],z);dst[r*ld+c]=z;
 }
}
template<class T>inline void left_solve(T*dst,std::size_t rows,std::size_t cols,std::size_t ld,const T*f,std::size_t ldf){
 for(std::size_t r=0;r<rows;++r)for(std::size_t c=0;c<cols;++c){
  T z=dst[r*ld+c];for(std::size_t k=0;k<r;++k)z=std::fma(-f[r*ldf+k],dst[k*ld+c],z);dst[r*ld+c]=z;
 }
}
template<class Api,class T>inline void pivot(Api&api,T*m,std::size_t p,std::size_t b,const T*fp,std::size_t ldp,bool blas){
 const auto d=p+b;CG_SPLIT_PREFIX27_PIVOT_SCOPE(m,p,b,fp,ldp,blas);
 for(std::size_t r=0;r<p;++r)std::rotate(m+r*d,m+r*d+b,m+(r+1)*d);
 if(fp){
  if(blas)api.basis_trmm(CblasRowMajor,CblasRight,CblasLower,CblasNoTrans,CblasUnit,int(p),int(p),1.0,fp,int(ldp),m,int(d));
  else right_lower(m,p,p,d,fp,ldp);
 }
}
template<class Api,class T>inline void rest(Api&api,T*m,std::size_t p,std::size_t b,const T*fp,std::size_t ldp,const T*fv,std::size_t ldv,bool blas){
 const auto d=p+b;CG_SPLIT_PREFIX27_REST_SCOPE(m,p,b,fp,ldp,fv,ldv,blas);
 auto*e=m+p;auto*h=m+p*d;auto*vn=h+p;
 if(blas){
  if(fv){
   api.basis_trmm(CblasRowMajor,CblasRight,CblasLower,CblasNoTrans,CblasUnit,int(p),int(b),1.0,fv,int(ldv),e,int(d));
   api.basis_trmm(CblasRowMajor,CblasRight,CblasLower,CblasNoTrans,CblasUnit,int(b),int(b),1.0,fv,int(ldv),vn,int(d));
  }
  if(fp)api.basis_trmm(CblasRowMajor,CblasRight,CblasLower,CblasNoTrans,CblasUnit,int(b),int(p),1.0,fp,int(ldp),h,int(d));
  api.basis_trsm(CblasRowMajor,CblasLeft,CblasLower,CblasNoTrans,CblasUnit,int(p),int(b),1.0,m,int(d),e,int(d));
  api.basis_trsm(CblasRowMajor,CblasLeft,CblasLower,CblasNoTrans,CblasUnit,int(b),int(p),1.0,vn,int(d),h,int(d));
 }else{
  right_lower(e,p,b,d,fv,ldv);right_lower(vn,b,b,d,fv,ldv);right_lower(h,b,p,d,fp,ldp);
  left_solve(e,p,b,d,m,d);left_solve(h,b,p,d,vn,d);
 }
}
} // namespace cg_split_prefix27
