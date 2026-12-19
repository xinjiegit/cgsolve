#pragma once
#include <dlfcn.h>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <iostream>
struct Backend {
 void* handle;std::string kind,config,core;int threads=0;
 Backend(){
  const char*k=getenv("LAPACK_BACKEND");kind=k?k:"modern";
  const char*path=(kind=="openblas"||kind=="armpl")?getenv("OPENBLAS_LIBRARY"):"/System/Library/Frameworks/Accelerate.framework/Accelerate";
  if(!path)throw std::runtime_error("missing library path");
  if(kind=="armpl"){std::string libpath(path);libpath=libpath.substr(0,libpath.find_last_of('/'))+"/libomp.dylib";if(!dlopen(libpath.c_str(),RTLD_NOW|RTLD_GLOBAL))throw std::runtime_error(dlerror());}
  handle=dlopen(path,RTLD_NOW|RTLD_LOCAL);if(!handle)throw std::runtime_error(dlerror());
  if(kind=="openblas"){
   auto set=(void(*)(int))symbol("scipy_openblas_set_num_threads",true);
   const char*t=getenv("OPENBLAS_NUM_THREADS");set(t?atoi(t):8);
   config=((const char*(*)())symbol("scipy_openblas_get_config",true))();
   core=((const char*(*)())symbol("scipy_openblas_get_corename",true))();
   threads=((int(*)())symbol("scipy_openblas_get_num_threads",true))();
  }else if(kind=="armpl"){
   int major=0,minor=0,patch=0;const char*tag=nullptr;((void(*)(int*,int*,int*,const char**))symbol("armplversion",true))(&major,&minor,&patch,&tag);
   config="ArmPL "+std::to_string(major)+"."+std::to_string(minor)+"."+std::to_string(patch)+" "+(tag?tag:"");
   const char*t=getenv("OMP_NUM_THREADS");threads=t?atoi(t):8;
   ((void(*)(int))dlsym(RTLD_DEFAULT,"omp_set_dynamic"))(0);
   ((void(*)(int))dlsym(RTLD_DEFAULT,"omp_set_num_threads"))(threads);
  }else if(kind!="modern"&&kind!="legacy"&&kind!="armpl")throw std::runtime_error("unknown backend");
  std::cerr<<"BACKEND "<<kind<<" config="<<config<<" core="<<core<<" threads="<<threads<<"\n";
 }
 void*symbol(const std::string&name,bool literal=false){
  auto s=literal?name:kind=="modern"?name+"$NEWLAPACK":(kind=="legacy"||kind=="armpl")?name+"_":"scipy_"+name+"_";
  auto p=dlsym(handle,s.c_str());if(!p)throw std::runtime_error("Missing symbol "+s);return p;
 }
};
inline Backend& backend(){static Backend b;return b;}
template<class T>struct Lapack {
 static std::string name(const char*s){return std::string(sizeof(T)==4?"s":"d")+s;}
 static void qr(I n,T*a,I ld,T*t,T*w,I l,I&info){
  static auto f=(void(*)(I*,I*,T*,I*,T*,T*,I*,I*))backend().symbol(name("geqrf"));f(&n,&n,a,&ld,t,w,&l,&info);
 }
 static void qb(I n,T*a,I ld,T*t,T*b,T*w,I l,I&info){I one=1;
  static auto f=(void(*)(const char*,const char*,I*,I*,I*,T*,I*,T*,T*,I*,T*,I*,I*,size_t,size_t))backend().symbol(name("ormqr"));f("L","T",&n,&one,&n,a,&ld,t,b,&ld,w,&l,&info,1,1);
 }
 static void tr(I n,T*a,I ld,T*b,I&info){I one=1;
  static auto f=(void(*)(const char*,const char*,const char*,I*,I*,T*,I*,T*,I*,I*,size_t,size_t,size_t))backend().symbol(name("trtrs"));f("U","N","N",&n,&one,a,&ld,b,&ld,&info,1,1,1);
 }
 static void lu(I n,T*a,I ld,I*p,I&info){static auto f=(void(*)(I*,I*,T*,I*,I*,I*))backend().symbol(name("getrf"));f(&n,&n,a,&ld,p,&info);}
 static void ls(I n,T*a,I ld,I*p,T*b,I&info){I one=1;static auto f=(void(*)(const char*,I*,I*,T*,I*,I*,T*,I*,I*,size_t))backend().symbol(name("getrs"));f("N",&n,&one,a,&ld,p,b,&ld,&info,1);}
 static void geqr(I n,T*a,I ld,T*t,I ts,T*w,I l,I&info){static auto f=(void(*)(I*,I*,T*,I*,T*,I*,T*,I*,I*))backend().symbol(name("geqr"));f(&n,&n,a,&ld,t,&ts,w,&l,&info);}
 static void gemqr(I n,T*a,I ld,T*t,I ts,T*b,T*w,I l,I&info){I one=1;static auto f=(void(*)(const char*,const char*,I*,I*,I*,T*,I*,T*,I*,T*,I*,T*,I*,I*,size_t,size_t))backend().symbol(name("gemqr"));f("L","T",&n,&one,&n,a,&ld,t,&ts,b,&ld,w,&l,&info,1,1);}
 static void geqrt(I n,T*a,I ld,T*t,I nb,T*w,I&info){static auto f=(void(*)(I*,I*,I*,T*,I*,T*,I*,T*,I*))backend().symbol(name("geqrt"));f(&n,&n,&nb,a,&ld,t,&nb,w,&info);}
 static void gemqrt(I n,T*a,I ld,T*t,I nb,T*b,T*w,I&info){I one=1;static auto f=(void(*)(const char*,const char*,I*,I*,I*,I*,T*,I*,T*,I*,T*,I*,T*,I*,size_t,size_t))backend().symbol(name("gemqrt"));f("L","T",&n,&one,&n,&nb,a,&ld,t,&nb,b,&ld,w,&info,1,1);}
 static void gels(I n,T*a,I ld,T*b,T*w,I l,I&info){I one=1;static auto f=(void(*)(const char*,I*,I*,I*,T*,I*,T*,I*,T*,I*,I*,size_t))backend().symbol(name("gels"));f("N",&n,&n,&one,a,&ld,b,&ld,w,&l,&info,1);}
};
