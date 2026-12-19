#pragma once
#include "two_sided_basis.hpp"
#include <cmath>
namespace cg_basis16 {
// Allocation-free path for a thread that cannot enter the required BLAS mode.
// It changes ordinary representation arithmetic, so the certificate still applies.
inline void form_scalar(Coefficients&c,const double*t,std::size_t ldt,bool permuted,
                        const double*fp,std::size_t ldp,const double*fv,std::size_t ldv){
 const auto p=c.p,b=c.b,d=c.d;
 const auto*a=t+(permuted?b:0);const auto*bb=t+(permuted?0:p);
 const auto*cc=t+p*ldt;const auto*dd=cc+p;
 auto*pn=c.pivot_basis();auto*vn=c.victim_basis();auto*e=c.enter();auto*h=c.leave();
 for(std::size_t i=0;i<p;++i)for(std::size_t j=0;j<p;++j){
  double z=0;
  if(j==i)z=1;
  else if(j<i){if(fp)for(auto k=j;k<=i;++k)z=std::fma(a[i*ldt+k],fp[k*ldp+j],z);else z=a[i*ldt+j];}
  pn[i*d+j]=z;
 }
 for(std::size_t i=0;i<b;++i)for(std::size_t j=0;j<b;++j){
  double z=0;
  if(j==i)z=1;
  else if(j<i){if(fv)for(auto k=j;k<=i;++k)z=std::fma(dd[i*ldt+k],fv[k*ldv+j],z);else z=dd[i*ldt+j];}
  vn[i*d+j]=z;
 }
 for(std::size_t i=0;i<p;++i)for(std::size_t j=0;j<b;++j){
  double z=0;if(fv)for(auto k=j;k<b;++k)z=std::fma(bb[i*ldt+k],fv[k*ldv+j],z);else z=bb[i*ldt+j];
  for(std::size_t k=0;k<i;++k)z=std::fma(-pn[i*d+k],e[k*d+j],z);
  e[i*d+j]=z;
 }
 for(std::size_t i=0;i<b;++i)for(std::size_t j=0;j<p;++j){
  double z=0;if(fp)for(auto k=j;k<p;++k)z=std::fma(cc[i*ldt+k],fp[k*ldp+j],z);else z=cc[i*ldt+j];
  for(std::size_t k=0;k<i;++k)z=std::fma(-vn[i*d+k],h[k*d+j],z);
  h[i*d+j]=z;
 }
}
// Scalar decode requires disjoint source/output, unless basis is identity.
inline void decode_scalar(std::size_t rows,std::size_t cols,const double*f,std::size_t ldf,
                          const double*z,std::size_t ldz,double*x,std::size_t ldx){
 if(!f){copy_rows(rows,cols,z,ldz,x,ldx);return;}
 for(std::size_t i=0;i<rows;++i)for(std::size_t j=0;j<cols;++j){
  double value=0;for(std::size_t k=0;k<=i;++k)value=std::fma(f[i*ldf+k],z[k*ldz+j],value);
  x[i*ldx+j]=value;
 }
}
inline void encode_scalar(std::size_t rows,std::size_t cols,const double*f,std::size_t ldf,
                          const double*x,std::size_t ldx,double*z,std::size_t ldz){
 copy_rows(rows,cols,x,ldx,z,ldz);if(!f)return;
 for(std::size_t i=0;i<rows;++i)for(std::size_t j=0;j<cols;++j){
  double value=z[i*ldz+j];for(std::size_t k=0;k<i;++k)value=std::fma(-f[i*ldf+k],z[k*ldz+j],value);
  z[i*ldz+j]=value;
 }
}
} // namespace cg_basis16
