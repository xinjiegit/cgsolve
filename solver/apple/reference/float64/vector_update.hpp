#pragma once
#include <arm_neon.h>
namespace stable_qr::detail {
// Only independent off-diagonal entries are vectorized. Each output remains
// exactly one FMA of the saved old operands. Coefficients/EFTs are unchanged.
template<class T, class R> void update_span(T* a,T* b,std::size_t k,std::size_t end,const R& r) {
    if (r.form==Form::ordinary) {
        if constexpr(std::is_same_v<T,float>) {
            for(;k+4<=end;k+=4) { auto v=vld1q_f32(a+k),w=vld1q_f32(b+k);
                vst1q_f32(a+k,vfmaq_n_f32(v,w,r.alpha)); vst1q_f32(b+k,vfmaq_n_f32(w,v,-r.beta)); }
        } else {
            for(;k+2<=end;k+=2) { auto v=vld1q_f64(a+k),w=vld1q_f64(b+k);
                vst1q_f64(a+k,vfmaq_n_f64(v,w,r.alpha)); vst1q_f64(b+k,vfmaq_n_f64(w,v,-r.beta)); }
        }
        for(;k<end;++k) {T v=a[k],w=b[k];a[k]=fma(r.alpha,w,v);b[k]=fma(-r.beta,v,w);}
    } else {
        if constexpr(std::is_same_v<T,float>) {
            for(;k+4<=end;k+=4) {auto v=vld1q_f32(a+k),w=vld1q_f32(b+k);
                vst1q_f32(a+k,vfmaq_n_f32(w,v,r.alpha));vst1q_f32(b+k,vfmaq_n_f32(vnegq_f32(v),w,r.beta));}
        } else {
            for(;k+2<=end;k+=2) {auto v=vld1q_f64(a+k),w=vld1q_f64(b+k);
                vst1q_f64(a+k,vfmaq_n_f64(w,v,r.alpha));vst1q_f64(b+k,vfmaq_n_f64(vnegq_f64(v),w,r.beta));}
        }
        for(;k<end;++k) {T v=a[k],w=b[k];a[k]=fma(r.alpha,v,w);b[k]=fma(r.beta,w,-v);}
    }
}
}
