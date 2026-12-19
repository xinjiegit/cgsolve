// Integer matrix-vector accumulation. The Python caller proves the global
// absolute-sum bound is < 2^126 before invoking this signed __int128 kernel.
#include <fstream>
#include <vector>
#include <iostream>
#include <string>
#include <algorithm>
#include <cmath>
#include <stdexcept>
using Z=__int128;
std::string str(Z v){if(!v)return "0";bool neg=v<0;if(neg)v=-v;std::string s;while(v){s.push_back('0'+int(v%10));v/=10;}if(neg)s.push_back('-');std::reverse(s.begin(),s.end());return s;}
template<class T>int run(char**v){
 int n=std::stoi(v[2]),aexp=std::stoi(v[4]),xexp=std::stoi(v[5]);
 std::vector<T>x(n),col(n),b(n);std::ifstream xf(v[6],std::ios::binary),f(v[1],std::ios::binary);xf.read((char*)x.data(),n*sizeof(T));if(!xf||xf.peek()!=EOF)throw std::runtime_error("x length");
 std::vector<Z>xi(n),r(n,0);Z an=0,bn=0;
 for(int i=0;i<n;++i){double z=std::ldexp(double(x[i]),xexp);xi[i]=Z(z);if(double(xi[i])!=z)throw std::runtime_error("x conversion");}
 for(int j=0;j<n;++j){f.read((char*)col.data(),n*sizeof(T));if(!f)throw std::runtime_error("A length");for(int i=0;i<n;++i){double z=std::ldexp(double(col[i]),aexp);auto a=(long long)z;if(double(a)!=z)throw std::runtime_error("A conversion");an+=Z(a)*a;r[i]-=Z(a)*xi[j];}}
 f.read((char*)b.data(),n*sizeof(T));if(!f||f.peek()!=EOF)throw std::runtime_error("b length");
 for(int i=0;i<n;++i){double z=std::ldexp(double(b[i]),aexp);auto bi=(long long)z;if(double(bi)!=z)throw std::runtime_error("b conversion");bn+=Z(bi)*bi;r[i]+=Z(bi)*(Z(1)<<xexp);}
 std::cout<<"{\"A_norm2_integer\":"<<str(an)<<",\"b_norm2_integer\":"<<str(bn)<<",\"residual_integers\":[";for(int i=0;i<n;++i){if(i)std::cout<<',';std::cout<<str(r[i]);}std::cout<<"]}\n";return 0;
}
int main(int argc,char**v){try{if(argc!=7)throw std::runtime_error("raw n bits aexp xexp solution");return std::stoi(v[3])==32?run<float>(v):run<double>(v);}catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 2;}}
