#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>
using I=int;
#include "backend.hpp"
double up(double x){return std::nextafter(x,INFINITY);}
double down(double x){return std::nextafter(x,-INFINITY);}
double norm(const std::vector<double>&x){double s=0;for(double v:x)s=std::fma(v,v,s);return std::sqrt(s);}
int main(int argc,char**argv){
 if(argc!=4)return 2;I n=std::stoi(argv[2]);std::string family=argv[3];
 std::uint64_t fpcr;asm volatile("mrs %0, fpcr":"=r"(fpcr));if(fpcr!=0)return 3;
 std::vector<double>a(size_t(n)*n),lu;std::ifstream in(argv[1],std::ios::binary);in.read((char*)a.data(),a.size()*8);if(!in)return 4;
 double f2=0,fl=0;for(double v:a){f2=std::fma(v,v,f2);fl=std::max(0.0,down(std::fma(v,v,fl)));}
 double fn=std::sqrt(f2);lu=a;std::vector<I> piv(n);I info=0;if(family!="Wilkinson")Lapack<double>::lu(n,lu.data(),n,piv.data(),info);if(info)return 5;
 auto solve=(void(*)(const char*,I*,I*,double*,I*,I*,double*,I*,I*,size_t))backend().symbol("dgetrs");
 auto apply_inverse=[&](std::vector<double>&v,bool transpose){
  if(family!="Wilkinson"){I one=1;solve(transpose?"T":"N",&n,&one,lu.data(),&n,piv.data(),v.data(),&n,&info,1);return;}
  if(!transpose){std::vector<double>out(n);double carry=0;for(I i=n-2;i>=0;--i){out[i]=(v[i]-v[i+1]+carry)*.5;carry=out[i];}out[n-1]=v[0]-out[0];v=out;}
  else{std::vector<double>out(n,0),adj=v;out[0]=v[n-1];adj[0]-=v[n-1];for(I i=0;i<n-1;++i){double t=.5*adj[i];out[i]+=t;out[i+1]-=t;if(i+1<n-1)adj[i+1]+=t;}v=out;}
 };
 std::vector<double>estimates,changes,residuals,bestx;double best=0;
 for(unsigned seed: {119u,337u}){
  std::mt19937 gen(seed);std::vector<double>x(n),y(n),z(n);for(auto&v:x)v=double(int(gen()%2001)-1000);double nx=norm(x);for(auto&v:x)v/=nx;
  double old=0,change=0,sigma=0;I one=1;
  for(int iteration=0;iteration<100;++iteration){
   y=x;apply_inverse(y,false);if(info)return 6;
   sigma=norm(y);z=y;apply_inverse(z,true);if(info)return 7;
   double nz=norm(z);if(!std::isfinite(nz)||nz==0)return 8;
   change=old?std::abs(sigma-old)/sigma:1;old=sigma;
   for(int i=0;i<n;++i)x[i]=z[i]/nz;
   if(iteration>12&&change<1e-11)break;
  }
  estimates.push_back(sigma*fn);changes.push_back(change);
  if(sigma>best){best=sigma;bestx=y;}
 }
 // Rigorous lower bound on K from any represented nonzero test vector x:
 // ||A^-1|| >= ||x|| / ||Ax||. All scalar bounds round outwards.
 double scale=norm(bestx);for(auto&v:bestx)v/=scale;
 double x2l=0,r2u=0;for(double v:bestx)x2l=std::max(0.0,down(std::fma(v,v,x2l)));
 for(I i=0;i<n;++i){double lo=0,hi=0;for(I j=0;j<n;++j){lo=down(std::fma(a[i+size_t(j)*n],bestx[j],lo));hi=up(std::fma(a[i+size_t(j)*n],bestx[j],hi));}double m=std::max(std::abs(lo),std::abs(hi));r2u=up(std::fma(m,m,r2u));}
 double kl=down(down(down(std::sqrt(x2l))/up(std::sqrt(r2u)))*down(std::sqrt(fl)));
 std::cout<<std::setprecision(17)<<"{\"n\":"<<n<<",\"K_estimates\":["<<estimates[0]<<","<<estimates[1]<<"],\"last_relative_changes\":["<<changes[0]<<","<<changes[1]<<"],\"frobenius_estimate\":"<<fn<<",\"K_lower\":"<<kl;
 if(family=="Grcar"){
  for(I j=0;j<n;++j)for(I i=0;i<n;++i){double want=(j>=i&&j<=i+3)?1.0:(i==j+1?-1.0:0.0);if(a[i+size_t(j)*n]!=want)return 9;}
  auto inv=(void(*)(I*,double*,I*,I*,double*,I*,I*))backend().symbol("dgetri");double query=0;I lw=-1;inv(&n,lu.data(),&n,piv.data(),&query,&lw,&info);if(info)return 10;lw=I(query);std::vector<double>work(lw);inv(&n,lu.data(),&n,piv.data(),work.data(),&lw,&info);if(info)return 11;
  std::vector<double>br(n,0),bc(n,0),er(n,0),ec(n,0);
  for(I j=0;j<n;++j)for(I i=0;i<n;++i){double v=std::abs(lu[i+size_t(j)*n]);if(!std::isfinite(v))return 12;br[i]=up(br[i]+v);bc[j]=up(bc[j]+v);
   double lo=i==j?-1.:0.,hi=lo;
   if(i>0){lo=down(std::fma(-1.,lu[i-1+size_t(j)*n],lo));hi=up(std::fma(-1.,lu[i-1+size_t(j)*n],hi));}
   for(I k=i;k<std::min(n,i+4);++k){lo=down(std::fma(1.,lu[k+size_t(j)*n],lo));hi=up(std::fma(1.,lu[k+size_t(j)*n],hi));}
   double e=std::max(std::abs(lo),std::abs(hi));er[i]=up(er[i]+e);ec[j]=up(ec[j]+e);
  }
  auto mx=[](auto&v){return *std::max_element(v.begin(),v.end());};double rho=up(std::sqrt(up(mx(er)*mx(ec))));
  double bn=up(std::sqrt(up(mx(br)*mx(bc))));double ku=rho<1?up(up(bn/down(1-rho))*up(std::sqrt(double(5*n-7)))):INFINITY;
  if(!std::isfinite(ku))return 13;
  std::cout<<",\"inverse_residual_norm_upper\":"<<rho<<",\"inverse_norm_upper\":"<<up(bn/down(1-rho))<<",\"K_upper\":"<<ku;
 }
 std::cout<<"}\n";
}
