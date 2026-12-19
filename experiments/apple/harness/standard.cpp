#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#include <fstream>
#include <vector>
#include <iostream>
#include <iomanip>
#include <cmath>
#include <chrono>
using I=__LAPACK_int;
#include "backend.hpp"
template<class T> int run(char**v){
 I n=std::stoi(v[2]),ld=n,info=0;std::vector<T>a(size_t(n)*n),b(n),tau(n);
 std::ifstream f(v[1],std::ios::binary);f.read((char*)a.data(),a.size()*sizeof(T));f.read((char*)b.data(),b.size()*sizeof(T));if(!f||f.peek()!=EOF)throw std::runtime_error("input length");
 T q1=0,q2=0;I i1=0,i2=0,iq=0,io=0,it=0;
 unsigned long long fpcr;asm volatile("mrs %0, fpcr":"=r"(fpcr));if(fpcr&((1ull<<24)|(3ull<<22)))throw std::runtime_error("FPCR");
 auto t=std::chrono::steady_clock::now();
 Lapack<T>::qr(n,a.data(),ld,tau.data(),&q1,-1,i1);
 Lapack<T>::qb(n,a.data(),ld,tau.data(),b.data(),&q2,-1,i2);
 bool valid=i1==0&&i2==0&&std::isfinite(q1)&&std::isfinite(q2)&&q1>=1&&q2>=1;
 if(valid){std::vector<T>w1((size_t)q1),w2((size_t)q2);
 Lapack<T>::qr(n,a.data(),ld,tau.data(),w1.data(),I(q1),iq);
 if(iq==0)Lapack<T>::qb(n,a.data(),ld,tau.data(),b.data(),w2.data(),I(q2),io);
 if(iq==0&&io==0)Lapack<T>::tr(n,a.data(),ld,b.data(),it);
 valid=iq==0&&io==0&&it==0;}
 bool finite=true;for(T x:b)finite=finite&&std::isfinite(x);valid=valid&&finite;
 std::ofstream out(v[4],std::ios::binary);out.write((char*)b.data(),b.size()*sizeof(T));if(!out)throw std::runtime_error("write");
 std::cout<<std::setprecision(17)<<"{\"valid\":"<<(valid?"true":"false")<<",\"finite\":"<<(finite?"true":"false")<<",\"query_info\":["<<i1<<","<<i2<<"],\"solve_info\":["<<iq<<","<<io<<","<<it<<"],\"geqrf_lwork\":"<<q1<<",\"ormqr_lwork\":"<<q2<<",\"fpcr\":"<<fpcr<<",\"elapsed_s\":"<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<"}\n";return 0;
}
int main(int argc,char**v){try{if(argc!=5)throw std::runtime_error("raw n bits output");return std::stoi(v[3])==32?run<float>(v):run<double>(v);}catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 2;}}
