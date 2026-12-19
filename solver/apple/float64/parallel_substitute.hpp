#pragma once
// Exact descending-column compensated block substitution.
// Copied from the release's contiguous update; only row bounds change.
inline void substitute_update_range(State<float>&s,const float*col,float alpha,std::size_t first,std::size_t last){
    auto a=vdupq_n_f32(alpha);std::size_t i=first;
        for(;i+4<=last;i+=4){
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
        for(;i<last;++i)if(col[i]!=0.f)s.rhs[i]=add_product(alpha,col[i],s.rhs[i]);
    
}
// Copied from the release's contiguous update; only row bounds change.
inline void substitute_update_range(State<double>&s,const double*col,double alpha,std::size_t first,std::size_t last){
    auto a=vdupq_n_f64(alpha);std::size_t i=first;
        for(;i+2<=last;i+=2){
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
        for(;i<last;++i)if(col[i]!=0.0)s.rhs[i]=add_product(alpha,col[i],s.rhs[i]);
    
}
#ifndef CG_PARALLEL_SUBSTITUTE_MIN_N
#define CG_PARALLEL_SUBSTITUTE_MIN_N 2048
#endif

// One parked, non-reentrant team per calling thread. It is separate from the
// elimination team's parked workers and shared by the two scalar formats.
inline ResidentTeam& substitution_team(){
    static thread_local auto owner=std::make_unique<ResidentTeam>(7,1);
    return *owner;
}
inline std::uint64_t substitution_fpcr(){
    std::uint64_t value;asm volatile("mrs %0, fpcr":"=r"(value));return value;
}

template<class T> struct SubstitutionBlockJob{
    static constexpr std::size_t row_block=128;
    static_assert(row_block%4==0);
    State<T>&s;
    const T*factor;
    const std::size_t ld,begin,end,targets;
    const std::uint64_t expected_fpcr;
    std::atomic<std::size_t> next{0};
    SubstitutionBlockJob(State<T>&state,const T*f,std::size_t leading,std::size_t b,std::size_t e,std::uint64_t fpcr)
      :s(state),factor(f),ld(leading),begin(b),end(e),targets((b+row_block-1)/row_block),expected_fpcr(fpcr){}
    static void worker(void*raw,std::size_t) noexcept {
        auto&job=*static_cast<SubstitutionBlockJob*>(raw);
        // A skipped worker claims nothing. Eligible peers and the caller drain
        // the same queue, so no RHS update needs to be repeated or rolled back.
        if(substitution_fpcr()!=job.expected_fpcr)return;
        for(;;){
            const auto target=job.next.fetch_add(1,std::memory_order_relaxed);
            if(target>=job.targets)return;
            const auto first=target*row_block,last=std::min(job.begin,first+row_block);
            for(auto cursor=job.end;cursor>job.begin;--cursor){
                const auto j=cursor-1;
                substitute_update_range(job.s,job.factor+j*job.ld,-job.s.solution[j],first,last);
            }
        }
    }
};

template<class T> void blocked_contiguous_substitute(State<T>&s,const T*factor,std::size_t ld){
    constexpr std::size_t block=sizeof(T)==4?128:64;
    static_assert(block%4==0);
    if(s.n<=block||s.n<CG_PARALLEL_SUBSTITUTE_MIN_N){serial_contiguous_substitute(s,factor,ld);return;}
    auto&team=substitution_team();
    const auto fpcr=substitution_fpcr();
    struct BatchGuard{
        ResidentTeam&team;
        ~BatchGuard() noexcept {team.end_batch();}
    } batch_guard{team};
    team.begin_batch();
    for(auto end=s.n;end;){
        const auto begin=((end-1)/block)*block;
        // All columns above end have already reached every RHS row. Within
        // this block preserve the original quotient and descending-j updates.
        for(auto cursor=end;cursor>begin;--cursor){
            const auto j=cursor-1;
            const T*col=factor+j*ld;
            s.solution[j]=corrected_quotient(Pair<T>{col[j],s.diagonal_low[j]},s.rhs[j]);
            substitute_update_range(s,col,-s.solution[j],begin,j);
        }
        if(begin){
            // submit's release publishes completed solution words. Callback
            // acquire, exclusive target claims and wait's acquire join give a
            // barrier before the next block reads its updated RHS values.
            SubstitutionBlockJob<T> job(s,factor,ld,begin,end,fpcr);
            struct PhaseGuard{
                ResidentTeam&team;bool submitted=false;
                ~PhaseGuard() noexcept {if(submitted)team.wait();}
            } phase_guard{team};
            team.submit(&SubstitutionBlockJob<T>::worker,&job);
            phase_guard.submitted=true;
            SubstitutionBlockJob<T>::worker(&job,0);
            team.wait();
            phase_guard.submitted=false;
        }
        end=begin;
    }
}

inline void contiguous_substitute(State<float>&s,const float*factor,std::size_t ld){blocked_contiguous_substitute(s,factor,ld);}
inline void contiguous_substitute(State<double>&s,const double*factor,std::size_t ld){blocked_contiguous_substitute(s,factor,ld);}
