#pragma once
// Exact ordinary/unscaled branch of apply_panel, with eligibility checked once
// for the complete coefficient batch. The same inactive SIMD lanes are computed
// and masked out, preserving every stored word and the original operation order.
inline void gen_apply_ordinary_panel(State<float>&s,std::size_t p,std::size_t i,
                                     std::size_t end,float alpha,float beta){
    auto*v=&s.cell(p,end-16),*w=&s.cell(i,end-16);
    const auto col=(p+1)%16;if(col==0)return;
    const uint32x4_t indices={0,1,2,3};
    for(auto k=col&~std::size_t(3);k<16;k+=4){
        auto a=vld1q_f32(v+k),b=vld1q_f32(w+k);
        auto aa=vfmaq_n_f32(a,b,alpha),bb=vfmaq_n_f32(b,a,-beta);
        auto mask=vcgeq_u32(vaddq_u32(indices,vdupq_n_u32(k)),vdupq_n_u32(col));
        vst1q_f32(v+k,vbslq_f32(mask,aa,a));vst1q_f32(w+k,vbslq_f32(mask,bb,b));
    }
}
inline void gen_apply_ordinary_panel(State<double>&s,std::size_t p,std::size_t i,
                                     std::size_t end,double alpha,double beta){
    auto*v=&s.cell(p,end-16),*w=&s.cell(i,end-16);
    const auto col=(p+1)%16;if(col==0)return;
    const uint64x2_t indices={0,1};
    for(auto k=col&~std::size_t(1);k<16;k+=2){
        auto a=vld1q_f64(v+k),b=vld1q_f64(w+k);
        auto aa=vfmaq_n_f64(a,b,alpha),bb=vfmaq_n_f64(b,a,-beta);
        auto mask=vcgeq_u64(vaddq_u64(indices,vdupq_n_u64(k)),vdupq_n_u64(col));
        vst1q_f64(v+k,vbslq_f64(mask,aa,a));vst1q_f64(w+k,vbslq_f64(mask,bb,b));
    }
}

#include "gen_stream_columns22.hpp"

template<std::size_t Count,class T,class Mask>
inline bool gen_finalize_ordinary_batch(State<T>&s,std::size_t j,std::size_t rank,
                                        std::size_t end,std::size_t first,
                                        PanelRecords<T>&columns,
                                        const T*alpha,const T*beta,const T*top_weight,
                                        const T*bottom_weight,const T*hi,const T*lo,
                                        const Mask*forms){
    // Reject before unsigned subtraction. Every lane's p is in this full tile
    // and its victim is outside it, so apply_panel's diagonal path is irrelevant.
    if(end<16||end%16||j<end-16||j+Count>end||rank<j+Count-1||rank-(j+Count-1)<end)
        return false;
    const T limit=encode_power_of_two(T{1},Format<T>::weight_limit);
    for(std::size_t k=0;k<Count;++k)
        if(!forms[k]||!(top_weight[k]<=limit&&bottom_weight[k]<=limit))return false;
    // weight<=limit implies maintain_weight(weight) returns the same word with
    // shift0. NaNs/+infinity reject; negative/zero values also follow its shift0
    // branch, so this guard does not assume extra floating-point range premises.
#ifdef CG_GEN_FINALIZE_TEST_HOOK
    CG_GEN_FINALIZE_TEST_HOOK(Count,j,rank,end);
#endif
    if constexpr(Count==8&&sizeof(T)==4){
        if(columns.streamed22&&end-columns.first==16){
            if(j==columns.first){
                gen_stream_finish22<0>(s,j,rank,end,first,columns,alpha,beta,top_weight,bottom_weight,hi,lo);return true;
            }
            if(j==columns.first+8){
                gen_stream_finish22<8>(s,j,rank,end,first,columns,alpha,beta,top_weight,bottom_weight,hi,lo);return true;
            }
        }
    }
    for(std::size_t k=0;k<Count;++k){
        const auto p=j+k,i=rank-p;
        s.weight[p]=top_weight[k];s.weight[i]=bottom_weight[k];
        gen_apply_ordinary_panel(s,p,i,end,alpha[k],beta[k]);
        s.cell(p,p)=hi[k];s.diagonal_low[p]=lo[k];s.cell(i,p)=T{0};
        columns.bank[(p-first)*s.n+i]=typename PanelRecords<T>::Params{
            alpha[k],beta[k],0,0,Form::ordinary};
    }
    return true;
}
