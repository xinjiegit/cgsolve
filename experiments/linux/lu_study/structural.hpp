#include "kernels.hpp"
#include <vector>
#include <algorithm>
using namespace stable_qr::detail;
using I=int;
template<class T> bool equal_span(const T*p,size_t n,T v){for(size_t i=0;i<n;++i)if(p[i]!=v)return false;return true;}
template<class T> UInt<T> largest_input(const T*A,size_t n,size_t ld){UInt<T> m=0;for(size_t j=0;j<n;++j)for(size_t i=0;i<n;++i)m=std::max(m,bits(A[i+j*ld])&~sign_mask<T>);return m;}
template<class T> bool recognized(I n,const T*a,I ld){
    if(n<32)return false;
    for(I j=0;j<n;++j){
        if(!equal_span(a+j*ld,std::size_t(j+1),a[j+j*ld]))return false;
        if(j+2<n&&!equal_span(a+j*ld+j+2,std::size_t(n-j-2),T(0)))return false;
    }
    return true;
}
template<class T> T subtract(T a,T b){return stable_qr::detail::sub(a,b);}
template<class T> int structural(I n,const T*a,I ld,const T*b,T*x,T*factor,bool plain){
    auto largest=largest_input(a,std::size_t(n),std::size_t(ld));
    if(largest>=exponent_mask<T>)return -3;
    for(I i=0;i<n;++i){if(!finite(b[i]))return -3;largest=std::max(largest,bits(b[i])&~sign_mask<T>);}
    int shift=0;if(largest){int e=binary_exponent(word<T>(largest));if(e>Format<T>::preparation_limit||e<-Format<T>::preparation_limit)shift=-e;}
    // Check reverse scaling on every input, including repeated upper entries.
    if(shift!=0)for(I j=0;j<n;++j)for(I i=0;i<n;++i){T t;if(!exact_input_scale(a[i+j*ld],shift,t))return -3;}
    std::vector<T> rhs(n),sub(n);std::vector<Pair<T>> diag(n),c(n);
    for(I i=0;i<n;++i)if(!exact_input_scale(b[i],shift,rhs[i]))return -3;
    for(I i=0;i<n;++i){T d;if(!exact_input_scale(a[i+i*ld],shift,d))return -3;
        if(i+1<n&&!exact_input_scale(a[i+1+i*ld],shift,sub[i]))return -3;
        if(i+1<n){diag[i]=plain?Pair<T>{subtract(d,sub[i]),0}:fast_sum(d,-sub[i]);c[i]=plain?Pair<T>{subtract(rhs[i],rhs[i+1]),0}:fast_sum(rhs[i],-rhs[i+1]);}
        else {diag[i]={d,0};c[i]={rhs[i],0};}
        if(diag[i].high==0)return i+1;
    }
    for(I j=0;j<n;++j){for(I i=0;i<n;++i)factor[i+j*ld]=0;factor[j+j*ld]=diag[j].high;if(j+1<n)factor[j+1+j*ld]=sub[j];}
    for(I i=0;i<n;++i){auto z=c[i];if(i>0){if(plain)z={fma(-sub[i-1],x[i-1],z.high),0};else z=correct(-sub[i-1],Pair<T>{x[i-1],0},z);}
        x[i]=plain?divide(z.high,diag[i].high):corrected_quotient(diag[i],z);if(!finite(x[i]))return -2;}
    return 0;
}
