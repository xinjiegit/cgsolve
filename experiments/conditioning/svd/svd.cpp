#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#include <dlfcn.h>
#include <fstream>
#include <vector>
#include <iostream>
#include <iomanip>
#include <cmath>
#include <chrono>
#include <stdexcept>
using I=__LAPACK_int;
int main(int argc,char**v){try{
 if(argc!=3)throw std::runtime_error("usage: float64_raw n");
 I n=std::stoi(v[2]),ld=n,one=1,info=0,lwork=-1;char job='N';
 std::vector<double>a(size_t(n)*n),s(n);std::vector<I>iw(8*n);
 std::ifstream f(v[1],std::ios::binary);f.read((char*)a.data(),a.size()*sizeof(double));if(!f)throw std::runtime_error("short input");
 void*h=dlopen("/System/Library/Frameworks/Accelerate.framework/Accelerate",RTLD_NOW|RTLD_LOCAL);if(!h)throw std::runtime_error(dlerror());
 auto gesdd=(void(*)(const char*,I*,I*,double*,I*,double*,double*,I*,double*,I*,double*,I*,I*,I*,size_t))dlsym(h,"dgesdd$NEWLAPACK");if(!gesdd)throw std::runtime_error("missing dgesdd$NEWLAPACK");
 double query=0,u=0,vt=0;gesdd(&job,&n,&n,a.data(),&ld,s.data(),&u,&one,&vt,&one,&query,&lwork,iw.data(),&info,1);
 if(info||!std::isfinite(query)||query<1)throw std::runtime_error("workspace query");lwork=I(query);std::vector<double>w(lwork);
 // Reload A after query, so SVD always receives the original stored entries.
 f.clear();f.seekg(0);f.read((char*)a.data(),a.size()*sizeof(double));if(!f)throw std::runtime_error("reload");
 unsigned long long fpcr;asm volatile("mrs %0, fpcr":"=r"(fpcr));if(fpcr&((1ull<<24)|(3ull<<22)))throw std::runtime_error("FPCR");
 auto t=std::chrono::steady_clock::now();gesdd(&job,&n,&n,a.data(),&ld,s.data(),&u,&one,&vt,&one,w.data(),&lwork,iw.data(),&info,1);
 bool valid=info==0;for(I i=0;i<n;++i)valid=valid&&std::isfinite(s[i])&&s[i]>0&&(i==0||s[i]<=s[i-1]);
 std::cout<<std::setprecision(17)<<"{\"info\":"<<info<<",\"valid\":"<<(valid?"true":"false")<<",\"lwork\":"<<lwork<<",\"fpcr\":"<<fpcr<<",\"elapsed_s\":"<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<",\"singular_values\":[";
 for(I i=0;i<n;++i){if(i)std::cout<<',';std::cout<<s[i];}std::cout<<"]}\n";return 0;
 }catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 2;}}
