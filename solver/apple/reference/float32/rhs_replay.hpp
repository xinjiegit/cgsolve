template<class T> void rhs_single(State<T>&s,const PanelRecords<T>&bank,std::size_t j,std::size_t i){
    const auto r=bank.gate(j,i);if(r.form==Form::identity)return;
    const auto v=s.rhs[j],w=s.rhs[i];
    if(r.form==Form::ordinary){s.rhs[j]=deferred_correct(r.alpha,w,v);s.rhs[i]=deferred_correct(-r.beta,v,w);}
    else{s.rhs[j]=deferred_correct(r.alpha,v,w);s.rhs[i]=deferred_correct(r.beta,w,Pair<T>{-v.high,-v.low});}
    if(r.top_shift)scale_pair(s.rhs[j],r.top_shift);
    if(r.bottom_shift)scale_pair(s.rhs[i],r.bottom_shift);
}
template<class T> void rhs_pack(State<T>&s,const PanelRecords<T>&bank,std::size_t j,std::size_t rank){
    constexpr std::size_t G=sizeof(T)==4?2:1;
    T alpha[G*2],wh[G*2],wl[G*2],vh[G*2],vl[G*2],hi[G*2],lo[G*2];
    for(std::size_t k=0;k<G;++k){const auto p=j+k,i=rank-p;const auto r=bank.gate(p,i);const auto v=s.rhs[p],w=s.rhs[i];
        alpha[2*k]=r.alpha;
        if(r.form==Form::ordinary){
            alpha[2*k+1]=-r.beta;wh[2*k]=w.high;wh[2*k+1]=v.high;wl[2*k]=w.low;wl[2*k+1]=v.low;
            vh[2*k]=v.high;vh[2*k+1]=w.high;vl[2*k]=v.low;vl[2*k+1]=w.low;
        }else{
            alpha[2*k+1]=r.beta;wh[2*k]=v.high;wh[2*k+1]=w.high;wl[2*k]=v.low;wl[2*k+1]=w.low;
            vh[2*k]=w.high;vh[2*k+1]=-v.high;vl[2*k]=w.low;vl[2*k+1]=-v.low;
        }
    }
    if constexpr(sizeof(T)==4){
        auto a=vld1q_f32(alpha),w=vld1q_f32(wh),v=vld1q_f32(vh),p=vmulq_f32(a,w);
        auto pe=vfmaq_f32(vnegq_f32(p),a,w),sum=vaddq_f32(v,p);
        auto first=vcgeq_f32(vabsq_f32(v),vabsq_f32(p));
        auto big=vbslq_f32(first,v,p),small=vbslq_f32(first,p,v);
        auto se=vsubq_f32(small,vsubq_f32(sum,big));
        auto tail=vfmaq_f32(vld1q_f32(vl),a,vld1q_f32(wl));
        vst1q_f32(hi,sum);vst1q_f32(lo,vaddq_f32(vaddq_f32(pe,se),tail));
    }else{
        auto a=vld1q_f64(alpha),w=vld1q_f64(wh),v=vld1q_f64(vh),p=vmulq_f64(a,w);
        auto pe=vfmaq_f64(vnegq_f64(p),a,w),sum=vaddq_f64(v,p);
        auto first=vcgeq_f64(vabsq_f64(v),vabsq_f64(p));
        auto big=vbslq_f64(first,v,p),small=vbslq_f64(first,p,v);
        auto se=vsubq_f64(small,vsubq_f64(sum,big));
        auto tail=vfmaq_f64(vld1q_f64(vl),a,vld1q_f64(wl));
        vst1q_f64(hi,sum);vst1q_f64(lo,vaddq_f64(vaddq_f64(pe,se),tail));
    }
    for(std::size_t k=0;k<G;++k){const auto p=j+k,i=rank-p;const auto r=bank.gate(p,i);
        s.rhs[p]={hi[2*k],lo[2*k]};s.rhs[i]={hi[2*k+1],lo[2*k+1]};
        if(r.top_shift)scale_pair(s.rhs[p],r.top_shift);
        if(r.bottom_shift)scale_pair(s.rhs[i],r.bottom_shift);
    }
}
#include "rhs_resident24.hpp"
template<class T> void replay_rhs(State<T>&s,const PanelRecords<T>&bank){
    if constexpr(std::is_same_v<T,float>){
        if(bank.streamed22&&bank.end-bank.first==16&&!s.use_blocked&&s.n>=4096&&s.n<5120){
            replay_rhs_resident24(s,bank);return;
        }
        if(!bank.streamed22&&bank.end-bank.first==16&&s.n>=4096&&bank.groups.size()==4){
            bool valid=true;
            for(std::size_t k=0;k<4;++k)
                valid&=bank.groups[k].first==bank.first+4*k&&bank.groups[k].count==4;
            if(valid){replay_rhs_resident24(s,bank);return;}
        }
    }

    constexpr std::size_t G=sizeof(T)==4?2:1;
    // At rank j+i, distinct valid rotations act on disjoint row pairs.
    for(std::size_t rank=2*bank.first+1;rank<bank.end+s.n-1;++rank){
        const auto first=std::max(bank.first,rank>=s.n?rank-s.n+1:0);
        const auto end=std::min(bank.end,(rank+1)/2);
        auto j=first;
        for(;j+G<=end;j+=G){
            bool active=true;for(std::size_t k=0;k<G;++k)active&=bank.gate(j+k,rank-j-k).form!=Form::identity;
            if(active)rhs_pack(s,bank,j,rank);
            else for(std::size_t k=0;k<G;++k)rhs_single(s,bank,j+k,rank-j-k);
        }
        for(;j<end;++j)rhs_single(s,bank,j,rank-j);
    }
}
