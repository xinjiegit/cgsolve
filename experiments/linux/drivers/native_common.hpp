#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <dlfcn.h>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <memory>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <vector>
#include <link.h>
#include <sys/resource.h>
#include <time.h>
#include <dirent.h>
#include <sstream>
#include <unistd.h>
inline std::string json_string(const std::string&s){std::string r="\"";for(unsigned char c:s){if(c=='"'||c=='\\'){r+='\\';r+=c;}else if(c=='\n')r+="\\n";else if(c=='\r')r+="\\r";else if(c=='\t')r+="\\t";else if(c>=32)r+=c;}return r+'"';}
inline std::string read_text(const std::string&p){std::ifstream f(p);std::ostringstream s;s<<f.rdbuf();return s.str();}
inline std::string memory_policy(){const char*value=std::getenv("BENCH_NUMA_POLICY");std::string wanted=value?value:"bind1";int mode=wanted=="bind1"?2:wanted=="interleave"?3:0;unsigned long mask=mode==2?2:3;if(mode==0)throw std::runtime_error("explicit NUMA policy required");void*h=dlopen("libnuma.so.1",RTLD_NOW|RTLD_LOCAL);if(!h)throw std::runtime_error("libnuma policy control unavailable");auto set=(int(*)(int,const unsigned long*,unsigned long))dlsym(h,"set_mempolicy");auto get=(int(*)(int*,unsigned long*,unsigned long,void*,unsigned long))dlsym(h,"get_mempolicy");if(!set||!get||set(mode,&mask,64))throw std::runtime_error("set_mempolicy failed");int actual=-1;unsigned long actualmask=0;if(get(&actual,&actualmask,64,nullptr,0)||actual!=mode||actualmask!=mask)throw std::runtime_error("get_mempolicy verification failed");return wanted;}
inline std::string task_snapshot(){DIR*d=opendir("/proc/self/task");if(!d)return "[]";std::vector<std::string>ids;while(auto e=readdir(d)){std::string n=e->d_name;if(!n.empty()&&std::all_of(n.begin(),n.end(),[](char c){return c>='0'&&c<='9';}))ids.push_back(n);}closedir(d);std::sort(ids.begin(),ids.end());std::string result="[";bool comma=false;for(auto&id:ids){auto text=read_text("/proc/self/task/"+id+"/stat");auto k=text.rfind(')');if(k==std::string::npos)continue;std::istringstream f(text.substr(k+2));std::vector<std::string>a;for(std::string x;f>>x;)a.push_back(x);if(a.size()<37)continue;auto status=read_text("/proc/self/task/"+id+"/status");std::string cpus;auto pos=status.find("Cpus_allowed_list:");if(pos!=std::string::npos){auto end=status.find('\n',pos);cpus=status.substr(pos+18,end-pos-18);}if(comma)result+=',';comma=true;result+="{\"tid\":"+id+",\"start_ticks\":"+a[19]+",\"state\":"+json_string(a[0])+",\"utime_ticks\":"+a[11]+",\"stime_ticks\":"+a[12]+",\"last_cpu\":"+a[36]+",\"allowed_cpu_list\":"+json_string(cpus)+"}";}return result+"]";}
inline uint64_t ns(clockid_t c=CLOCK_MONOTONIC){timespec t{};if(clock_gettime(c,&t))throw std::runtime_error("clock");return uint64_t(t.tv_sec)*1000000000ULL+t.tv_nsec;}
template<class F>F sym(void*h,const std::string&n){auto p=dlsym(h,n.c_str());if(!p)throw std::runtime_error("missing symbol "+n);return reinterpret_cast<F>(p);}
inline int envint(const char*k,int fallback){auto v=std::getenv(k);return v?std::stoi(v):fallback;}
inline int loaded(struct dl_phdr_info*i,size_t,void*){if(i->dlpi_name&&*i->dlpi_name)std::cerr<<"loaded_object="<<i->dlpi_name<<'\n';return 0;}
struct Stats{uint64_t active=0,exchange=0,maintenance=0,haar=0;int shift=0,kind=0;};
template<class T>struct Input{
 int n;std::vector<T>A,b;std::vector<double>truth;std::vector<long double>r;long double anorm=0,bnorm=0,truthsq=0;
 Input(int N,const char*raw,const char*tr):n(N),A(size_t(N)*N),b(N),truth(N),r(N){
  if(N<1||N>5777)throw std::runtime_error("scope dimension");std::ifstream f(raw,std::ios::binary);if(!f.read((char*)A.data(),A.size()*sizeof(T))||!f.read((char*)b.data(),b.size()*sizeof(T))||f.peek()!=EOF)throw std::runtime_error("input length");
  std::ifstream t(tr,std::ios::binary);if(!t.read((char*)truth.data(),N*sizeof(double))||t.peek()!=EOF)throw std::runtime_error("truth length");
  for(T v:A){if(!std::isfinite(v))throw std::runtime_error("nonfinite input");anorm+=(long double)v*v;}for(T v:b){if(!std::isfinite(v))throw std::runtime_error("nonfinite rhs");bnorm+=(long double)v*v;}for(double v:truth){if(!std::isfinite(v))throw std::runtime_error("nonfinite truth");truthsq+=(long double)v*v;}anorm=std::sqrt(anorm);bnorm=std::sqrt(bnorm);if(!truthsq)throw std::runtime_error("zero reference");
 }
 std::array<long double,2> errors(const std::vector<T>&x){long double xsq=0,rsq=0,esq=0;for(int i=0;i<n;++i){r[i]=b[i];xsq+=(long double)x[i]*x[i];long double z=(long double)x[i]-truth[i];esq+=z*z;}for(int j=0;j<n;++j)for(int i=0;i<n;++i)r[i]-=(long double)A[size_t(j)*n+i]*x[j];for(auto z:r)rsq+=z*z;long double den=anorm*std::sqrt(xsq)+bnorm;return {std::sqrt(esq/truthsq),den?std::sqrt(rsq)/den:std::numeric_limits<long double>::quiet_NaN()};}
};
struct Sample{uint64_t wall=0,cpu=0,construct=0,destroy=0,stage=0,wall_start_ns=0,wall_end_ns=0;int info=0;bool finite=false,same=false;Stats stats;std::array<uint64_t,8> phases{};long double forward=-1,backward=-1;};
inline void number(long double v){if(std::isfinite(v)&&v>=0)std::cout<<v;else std::cout<<"null";}
inline void print(const Sample&s){std::cout<<"{\"wall_ns\":"<<s.wall<<",\"wall_start_ns\":"<<s.wall_start_ns<<",\"wall_end_ns\":"<<s.wall_end_ns<<",\"cpu_ns\":"<<s.cpu<<",\"construct_ns\":"<<s.construct<<",\"destroy_ns\":"<<s.destroy<<",\"general_path_stage\":"<<s.stage<<",\"info\":"<<s.info<<",\"finite\":"<<(s.finite?"true":"false")<<",\"same_words_as_warmup\":"<<(s.same?"true":"false")<<",\"forward\":";number(s.forward);std::cout<<",\"backward\":";number(s.backward);std::cout<<",\"phases_ns\":[";for(int i=0;i<8;++i){if(i)std::cout<<',';std::cout<<s.phases[i];}std::cout<<"],\"stats\":{\"active\":"<<s.stats.active<<",\"exchange\":"<<s.stats.exchange<<",\"maintenance\":"<<s.stats.maintenance<<",\"haar\":"<<s.stats.haar<<",\"shift\":"<<s.stats.shift<<",\"kind\":"<<s.stats.kind<<"}}";}
template<class T,class Factory>int measure(Input<T>&in,int reps,const char*out,Factory factory){
 bool lifecycle=envint("BENCH_ONESHOT",0),profile=envint("BENCH_PROFILE",0);int warmups=envint("BENCH_WARMUPS",1);if(warmups<1||reps<1)throw std::runtime_error("explicit warmups/reps");
 std::vector<T>x(in.n),warm(in.n);using W=decltype(factory(x.data()));W resident;uint64_t outside_construct=0,outside_destroy=0;
 if(!lifecycle){auto t=ns();resident=factory(x.data());outside_construct=ns()-t;}
 std::vector<Sample>samples;std::vector<std::pair<int,std::vector<T>>>different;std::vector<std::vector<T>>unique_words;std::string tasks_before="[]",tasks_after="[]",numa_before,numa_after,maps_before,maps_after;
 std::vector<std::array<long double,2>>unique_errors;int participants=0;size_t bytes=0;bool allgood=true;
 for(int k=-warmups;k<reps;++k){
  if(k==0){tasks_before=task_snapshot();numa_before=read_text("/proc/self/numa_maps");maps_before=read_text("/proc/self/maps");}
  std::fill(x.begin(),x.end(),std::numeric_limits<T>::quiet_NaN());Sample s;W local;
  auto c=ns(CLOCK_PROCESS_CPUTIME_ID),t=ns();
  if(lifecycle){auto a=profile?ns():0;local=factory(x.data());if(profile)s.construct=ns()-a;}
  auto&w=lifecycle?local:resident;s.info=w->solve(in,x.data());
  if(lifecycle){auto a=profile?ns():0;local.reset();if(profile)s.destroy=ns()-a;}
  s.wall=ns()-t;s.cpu=ns(CLOCK_PROCESS_CPUTIME_ID)-c;
  // Preserve the exact original CLOCK_MONOTONIC ROI. Both clocks have stopped;
  // these assignments add no clock call or work to the timed native region.
  s.wall_start_ns=t;s.wall_end_ns=t+s.wall;
  // Metadata and external diagnostics below are outside both clocks.
  if(!lifecycle){s.stats=resident->stats();s.stage=resident->stage();s.phases=resident->phases();participants=resident->participants();bytes=resident->bytes();}
  // Lifecycle timing deliberately excludes benchmark-only stats retrieval. General-path
  // instrumentation is checked in a separate untimed run bound to the same source.
  s.finite=std::all_of(x.begin(),x.end(),[](T z){return std::isfinite(z);});if(k<0&&k==-warmups){warm=x;s.same=true;}else s.same=std::memcmp(x.data(),warm.data(),x.size()*sizeof(T))==0;
  if(s.info||!s.finite)allgood=false;
  // Preserve every later output variant, including excluded warmups.
  if(!s.same)different.emplace_back(k,x);
  // Record variants first; expensive residual calculation is deferred until all timed calls end.
  samples.push_back(s);
 }
 tasks_after=task_snapshot();numa_after=read_text("/proc/self/numa_maps");maps_after=read_text("/proc/self/maps");
 const auto regions=resident?resident->regions():std::string("[]");
 if(resident){auto t=ns();resident.reset();outside_destroy=ns()-t;}
 auto geterrors=[&](const std::vector<T>&v){for(size_t i=0;i<unique_words.size();++i)if(!std::memcmp(v.data(),unique_words[i].data(),v.size()*sizeof(T)))return unique_errors[i];auto e=std::all_of(v.begin(),v.end(),[](T z){return std::isfinite(z);})?in.errors(v):std::array<long double,2>{-1,-1};unique_words.push_back(v);unique_errors.push_back(e);return e;};
 auto ew=geterrors(warm);for(auto&s:samples)if(s.same){s.forward=ew[0];s.backward=ew[1];}
 for(auto&[k,v]:different){auto e=geterrors(v);auto&s=samples[size_t(k+warmups)];s.forward=e[0];s.backward=e[1];std::ofstream f(std::string(out)+".sample"+std::to_string(k),std::ios::binary);f.write((const char*)v.data(),v.size()*sizeof(T));if(!f)throw std::runtime_error("variant solution write");}
 // Warmup variants are diagnostic only; a later warmup may differ and is not used for selection.
 rusage u{};getrusage(RUSAGE_SELF,&u);std::cout<<std::setprecision(21)<<"{\"n\":"<<in.n<<",\"bits\":"<<8*sizeof(T)<<",\"boundary\":\""<<(lifecycle?"lifecycle":"reusable")<<"\",\"profile\":"<<(profile?"true":"false")<<",\"workspace_metadata_collected\":"<<(!lifecycle?"true":"false")<<",\"warmups\":"<<warmups<<",\"requested_measured\":"<<reps<<",\"all_solve_status_finite\":"<<(allgood?"true":"false")<<",\"participants\":"<<participants<<",\"workspace_bytes\":"<<bytes<<",\"outside_construct_ns\":"<<outside_construct<<",\"outside_destroy_ns\":"<<outside_destroy<<",\"peak_rss_kib\":"<<u.ru_maxrss<<",\"samples\":[";
 for(size_t k=0;k<samples.size();++k){if(k)std::cout<<',';print(samples[k]);}std::cout<<"],\"unique_diagnostic_outputs\":"<<unique_words.size()<<",\"diagnostic_long_double_digits\":"<<std::numeric_limits<long double>::digits<<",\"task_clock_ticks_per_second\":"<<sysconf(_SC_CLK_TCK)<<",\"tasks_before_measured\":"<<tasks_before<<",\"tasks_after_measured\":"<<tasks_after<<",\"numa_maps_before_measured\":"<<json_string(numa_before)<<",\"numa_maps_after_measured\":"<<json_string(numa_after)<<",\"maps_before_measured\":"<<json_string(maps_before)<<",\"maps_after_measured\":"<<json_string(maps_after)<<",\"resident_workspace_regions\":"<<regions<<",\"input_A_address\":"<<uintptr_t(in.A.data())<<",\"input_A_bytes\":"<<in.A.size()*sizeof(T)<<",\"input_b_address\":"<<uintptr_t(in.b.data())<<",\"input_b_bytes\":"<<in.b.size()*sizeof(T)<<"}\n";
 // All solve calls, clocks, diagnostics and report serialization completed.
 // The first excluded warmup is always retained, even when the final output
 // differs. A sample matching it is reconstructed directly from .warmup.
 std::ofstream first_warm(std::string(out)+".warmup",std::ios::binary);
 first_warm.write((const char*)warm.data(),warm.size()*sizeof(T));
 if(!first_warm)throw std::runtime_error("first warmup solution write");
 std::ofstream f(out,std::ios::binary);f.write((const char*)x.data(),x.size()*sizeof(T));if(!f)throw std::runtime_error("solution write");dl_iterate_phdr(loaded,nullptr);return 0;
}
