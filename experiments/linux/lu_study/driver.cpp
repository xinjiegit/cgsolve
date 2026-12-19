#include "structural.hpp"
#include <dlfcn.h>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <chrono>
#include <stdexcept>
#include <xmmintrin.h>
#include <sched.h>
#include <unistd.h>
template<class F> F sym(void*h,const std::string&s){auto p=dlsym(h,s.c_str());if(!p)throw std::runtime_error(s+": "+dlerror());return reinterpret_cast<F>(p);}
std::string read(const char*p){std::ifstream f(p);return {std::istreambuf_iterator<char>(f),{}};}
template<class T> int run(int argc,char**v){
 // raw n bits method library out repetitions warmups threads panel flags
 int n=std::stoi(v[2]),reps=std::stoi(v[7]),warm=std::stoi(v[8]),threads=std::stoi(v[9]),panel=std::stoi(v[10]),flags=std::stoi(v[11]);std::string method=v[4],out=v[6];
 std::vector<T>raw(size_t(n)*(n+1)),a(size_t(n)*n),x(n),tau(n),work;std::vector<int>piv(n);
 std::ifstream in(v[1],std::ios::binary);in.read((char*)raw.data(),raw.size()*sizeof(T));if(!in||in.peek()!=EOF)throw std::runtime_error("input length");
 void*h=nullptr,*ws=nullptr;std::string p=sizeof(T)==4?"s":"d";int L=-1,one=1,info=0;T q=0,z=0;
 using Q=void(*)(const int*,const int*,T*,const int*,T*,T*,const int*,int*);
 using O=void(*)(const char*,const char*,const int*,const int*,const int*,const T*,const int*,const T*,T*,const int*,T*,const int*,int*,size_t,size_t);
 using R=void(*)(const char*,const char*,const char*,const int*,const int*,const T*,const int*,T*,const int*,int*,size_t,size_t,size_t);
 using F=void(*)(const int*,const int*,T*,const int*,int*,int*);
 using S=void(*)(const char*,const int*,const int*,const T*,const int*,const int*,T*,const int*,int*,size_t);
 Q qr=nullptr;O orm=nullptr;R tr=nullptr;F lu=nullptr;S ls=nullptr;using CS=int(*)(int,int,const T*,const T*,T*,void*);CS cs=nullptr;
 if(method=="qr"||method=="lu"||method=="csg") {h=dlopen(v[5],RTLD_NOW|RTLD_LOCAL);if(!h)throw std::runtime_error(dlerror());}
 if(method=="qr") {qr=sym<Q>(h,p+"geqrf_");orm=sym<O>(h,p+"ormqr_");tr=sym<R>(h,p+"trtrs_");qr(&n,&n,a.data(),&n,tau.data(),&q,&L,&info);if(info)throw std::runtime_error("GEQRF query");orm("L","T",&n,&one,&n,a.data(),&n,tau.data(),x.data(),&n,&z,&L,&info,1,1);if(info)throw std::runtime_error("ORMQR query");L=int(std::ceil(std::max(q,z)));work.resize(L);}
 if(method=="lu"){lu=sym<F>(h,p+"getrf_");ls=sym<S>(h,p+"getrs_");}
 if(method=="csg") {ws=sym<void*(*)(int,int,int,int)>(h,"hh_workspace_create")(n,sizeof(T)*8,panel,threads);if(!ws)throw std::runtime_error("workspace");sym<void(*)(void*,int,int)>(h,"gqr_configure")(ws,threads,flags);cs=sym<CS>(h,sizeof(T)==4?"hh_solve_only_f32":"hh_solve_only_f64");}
 std::ofstream(out+".maps")<<read("/proc/self/maps");std::ofstream(out+".status")<<read("/proc/self/status");std::ofstream(out+".numa")<<read("/proc/self/numa_maps");
 std::cout<<std::setprecision(17)<<"{\"query_geqrf\":"<<q<<",\"query_ormqr\":"<<z<<",\"lwork\":"<<L<<",\"mxcsr\":"<<_mm_getcsr()<<",\"calls\":[";
 for(int k=-warm;k<reps;++k){info=0;bool skipped=false,rec=false;int first=0,second=0,third=0;
 auto t=std::chrono::steady_clock::now();
 if(method=="qr"||method=="lu") {std::copy_n(raw.data(),a.size(),a.data());std::copy_n(raw.data()+a.size(),n,x.data());
 if(method=="qr"){qr(&n,&n,a.data(),&n,tau.data(),work.data(),&L,&info);first=info;if(!info){orm("L","T",&n,&one,&n,a.data(),&n,tau.data(),x.data(),&n,work.data(),&L,&info,1,1);second=info;}if(!info){tr("U","N","N",&n,&one,a.data(),&n,x.data(),&n,&info,1,1,1);third=info;}}
 else {lu(&n,&n,a.data(),&n,piv.data(),&info);first=info;if(!info){ls("N",&n,&one,a.data(),&n,piv.data(),x.data(),&n,&info,1);second=info;}else skipped=true;}}
 else if(method=="csg") info=cs(n,n,raw.data(),raw.data()+a.size(),x.data(),ws);
 else {rec=recognized(n,raw.data(),n);info=rec?structural(n,raw.data(),n,raw.data()+a.size(),x.data(),a.data(),method=="plain"):-99;}
 double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count();bool valid=info==0;for(T y:x)valid=valid&&std::isfinite(y);
 std::ofstream f(out+"."+std::to_string(k)+".bin",std::ios::binary);f.write((char*)x.data(),n*sizeof(T));
 if(k!=-warm)std::cout<<',';std::cout<<"{\"index\":"<<k<<",\"warmup\":"<<(k<0?"true":"false")<<",\"seconds\":"<<seconds<<",\"info\":"<<info<<",\"stage_info\":["<<first<<','<<second<<','<<third<<"],\"getrs_skipped\":"<<(skipped?"true":"false")<<",\"recognized\":"<<(rec?"true":"false")<<",\"valid\":"<<(valid?"true":"false")<<'}'<<std::flush;
 }
 std::cout<<"]}\n";if(ws)sym<void(*)(void*)>(h,"qrh_workspace_destroy")(ws);return 0;
}
int main(int argc,char**argv){try{if(argc!=12)throw std::runtime_error("raw n bits method lib output reps warmups threads panel flags");return std::stoi(argv[3])==32?run<float>(argc,argv):run<double>(argc,argv);}catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 1;}}
