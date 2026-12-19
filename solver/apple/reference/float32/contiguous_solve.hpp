// Use the already-exported, column-major factor for contiguous loads. Keep the
// original groups of four, zero-group rule, and every compensated arithmetic node.
inline void serial_contiguous_substitute(State<float>&s,const float*factor,std::size_t ld){
    static_assert(sizeof(Pair<float>)==2*sizeof(float));
    for(std::size_t cursor=s.n;cursor;--cursor){
        auto j=cursor-1;const float*col=factor+j*ld;
        s.solution[j]=corrected_quotient(Pair<float>{col[j],s.diagonal_low[j]},s.rhs[j]);
        const float alpha=-s.solution[j];auto a=vdupq_n_f32(alpha);std::size_t i=0;
        for(;i+4<=j;i+=4){
            auto w=vld1q_f32(col+i);
            if(vminvq_u32(vceqq_f32(w,vdupq_n_f32(0.f)))==0xffffffffu)continue;
            float words[8];std::memcpy(words,&s.rhs[i],sizeof(words));auto rhs=vld2q_f32(words);
            auto v=rhs.val[0],p=vmulq_f32(a,w);
            auto pe=vfmaq_f32(vnegq_f32(p),a,w),sum=vaddq_f32(v,p);
            auto first=vcgeq_f32(vabsq_f32(v),vabsq_f32(p));
            auto se=vsubq_f32(vbslq_f32(first,p,v),vsubq_f32(sum,vbslq_f32(first,v,p)));
            auto corr=vaddq_f32(vaddq_f32(pe,se),rhs.val[1]);
            auto result=vaddq_f32(sum,corr);auto choose=vcgeq_f32(vabsq_f32(sum),vabsq_f32(corr));
            auto tail=vsubq_f32(vbslq_f32(choose,corr,sum),vsubq_f32(result,vbslq_f32(choose,sum,corr)));
            float32x4x2_t out{{result,tail}};vst2q_f32(words,out);std::memcpy(&s.rhs[i],words,sizeof(words));
        }
        for(;i<j;++i)if(col[i]!=0.f)s.rhs[i]=add_product(alpha,col[i],s.rhs[i]);
    }
}

// Use the already-exported, column-major factor for contiguous loads. Keep the
// original groups of four, zero-group rule, and every compensated arithmetic node.
inline void serial_contiguous_substitute(State<double>&s,const double*factor,std::size_t ld){
    static_assert(sizeof(Pair<double>)==2*sizeof(double));
    for(std::size_t cursor=s.n;cursor;--cursor){
        auto j=cursor-1;const double*col=factor+j*ld;
        s.solution[j]=corrected_quotient(Pair<double>{col[j],s.diagonal_low[j]},s.rhs[j]);
        const double alpha=-s.solution[j];auto a=vdupq_n_f64(alpha);std::size_t i=0;
        for(;i+2<=j;i+=2){
            auto w=vld1q_f64(col+i);
            if((col[i]==0.0 && col[i+1]==0.0))continue;
            double words[4];std::memcpy(words,&s.rhs[i],sizeof(words));auto rhs=vld2q_f64(words);
            auto v=rhs.val[0],p=vmulq_f64(a,w);
            auto pe=vfmaq_f64(vnegq_f64(p),a,w),sum=vaddq_f64(v,p);
            auto first=vcgeq_f64(vabsq_f64(v),vabsq_f64(p));
            auto se=vsubq_f64(vbslq_f64(first,p,v),vsubq_f64(sum,vbslq_f64(first,v,p)));
            auto corr=vaddq_f64(vaddq_f64(pe,se),rhs.val[1]);
            auto result=vaddq_f64(sum,corr);auto choose=vcgeq_f64(vabsq_f64(sum),vabsq_f64(corr));
            auto tail=vsubq_f64(vbslq_f64(choose,corr,sum),vsubq_f64(result,vbslq_f64(choose,sum,corr)));
            float64x2x2_t out{{result,tail}};vst2q_f64(words,out);std::memcpy(&s.rhs[i],words,sizeof(words));
        }
        for(;i<j;++i)if(col[i]!=0.0)s.rhs[i]=add_product(alpha,col[i],s.rhs[i]);
    }
}

#include "parallel_substitute.hpp"
