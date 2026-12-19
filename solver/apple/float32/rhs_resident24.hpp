#pragma once
#ifndef CG_RHS_RESIDENT24_HOOK
#define CG_RHS_RESIDENT24_HOOK(event) ((void)0)
#endif
#ifndef CG_RHS_RESIDENT_SOA24_HOOK
#define CG_RHS_RESIDENT_SOA24_HOOK() ((void)0)
#endif
static_assert(std::is_trivially_copyable_v<Pair<float>>&&std::is_standard_layout_v<Pair<float>>);
static_assert(sizeof(Pair<float>)==8&&offsetof(Pair<float>,high)==0&&offsetof(Pair<float>,low)==4);
__attribute__((always_inline)) inline float32x4x2_t rhs_load_four_soa24(const Pair<float>*rows)noexcept{
 static_assert(sizeof(float32x4_t)==16&&std::is_trivially_copyable_v<float32x4_t>);
 float32x4_t first,second;
 std::memcpy(&first,rows,sizeof(first));std::memcpy(&second,rows+2,sizeof(second));
 return {{vuzp1q_f32(first,second),vuzp2q_f32(first,second)}};
}
__attribute__((always_inline)) inline void rhs_store_four_soa24(Pair<float>*rows,float32x4_t high,float32x4_t low)noexcept{
 const auto first=vzip1q_f32(high,low),second=vzip2q_f32(high,low);
 std::memcpy(rows,&first,sizeof(first));std::memcpy(rows+2,&second,sizeof(second));
}
__attribute__((always_inline)) inline float32x4_t rhs_reverse_four_soa24(float32x4_t value)noexcept{
 const auto pairs=vrev64q_f32(value);return vextq_f32(pairs,pairs,2);
}
struct RhsResident24 {
 State<float>&s;const std::size_t first;
 std::array<float32x4_t,4> high,low;bool dirty=false;
 explicit RhsResident24(State<float>&state,std::size_t f):s(state),first(f){reload();CG_RHS_RESIDENT24_HOOK(0);}
 __attribute__((always_inline)) inline void reload()noexcept{
  for(std::size_t k=0;k<4;++k){const auto words=rhs_load_four_soa24(s.rhs.data()+first+4*k);high[k]=rhs_reverse_four_soa24(words.val[0]);low[k]=rhs_reverse_four_soa24(words.val[1]);}
  dirty=false;CG_RHS_RESIDENT24_HOOK(4);
 }
 __attribute__((always_inline)) inline void flush()noexcept{
  if(!dirty)return;
  for(std::size_t k=0;k<4;++k)rhs_store_four_soa24(s.rhs.data()+first+4*k,rhs_reverse_four_soa24(high[k]),rhs_reverse_four_soa24(low[k]));
  dirty=false;CG_RHS_RESIDENT24_HOOK(3);
 }
 ~RhsResident24()noexcept{flush();}
};
inline void rhs_rank_original24(State<float>&s,const PanelRecords<float>&bank,std::size_t rank){
    constexpr std::size_t G=2;
    CG_RHS_RESIDENT24_HOOK(2);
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
struct RhsFourWordsSoA24 {float32x4_t high,low;};
__attribute__((always_inline)) inline RhsFourWordsSoA24 rhs_deferred_four_soa24(
 float32x4_t a,float32x4_t w,float32x4_t wl,float32x4_t v,float32x4_t vl)noexcept{
 auto p=vmulq_f32(a,w);
 auto pe=vfmaq_f32(vnegq_f32(p),a,w),sum=vaddq_f32(v,p);
 auto first=vcgeq_f32(vabsq_f32(v),vabsq_f32(p));
 auto big=vbslq_f32(first,v,p),small=vbslq_f32(first,p,v);
 auto se=vsubq_f32(small,vsubq_f32(sum,big));
 auto tail=vfmaq_f32(vl,a,wl);
 return {sum,vaddq_f32(vaddq_f32(pe,se),tail)};
}
template<std::size_t K>
__attribute__((always_inline)) inline void rhs_four_resident_soa24(State<float>&s,
 const PanelRecords<float>&bank,std::size_t rank,RhsResident24&cache,Pair<float>*const rhs24,const PanelRecords<float>::Params*const records24,
 std::size_t record_stride24,std::size_t record_first24){
 static_assert(K<16&&K%4==0);
 constexpr std::size_t G=K/4;
 float alpha[4],beta[4];
 for(std::size_t k=0;k<4;++k){const auto p=cache.first+K+k,i=rank-p;const auto&r=records24[(p-record_first24)*record_stride24+i];alpha[3-k]=r.alpha;beta[3-k]=r.beta;}
 auto*const victim=rhs24+(rank-cache.first-K-3);
 const auto input=rhs_load_four_soa24(victim);
 const auto wh=input.val[0],wl=input.val[1];
 const auto top=rhs_deferred_four_soa24(vld1q_f32(alpha),wh,wl,cache.high[G],cache.low[G]);
 const auto bottom=rhs_deferred_four_soa24(vnegq_f32(vld1q_f32(beta)),cache.high[G],cache.low[G],wh,wl);
 cache.high[G]=top.high;cache.low[G]=top.low;
 rhs_store_four_soa24(victim,bottom.high,bottom.low);
 CG_RHS_RESIDENT_SOA24_HOOK();
 if constexpr(K+4<16)rhs_four_resident_soa24<K+4>(s,bank,rank,cache,rhs24,records24,record_stride24,record_first24);
}
inline void replay_rhs_resident24(State<float>&s,const PanelRecords<float>&bank){
    const auto first=bank.first,end=bank.end;
    auto steady_first=2*first+31;
    if(bank.streamed22){
        for(const auto&group:bank.stream_groups22)
            steady_first=std::max(steady_first,group.suffix+group.first+3);
    }else{
        for(const auto&group:bank.groups)
            steady_first=std::max(steady_first,group.suffix+group.first+3);
    }
    const auto steady_end=first+s.n;
    if(steady_first>=steady_end){
        for(auto rank=2*first+1;rank<end+s.n-1;++rank)rhs_rank_original24(s,bank,rank);
        return;
    }
    for(auto rank=2*first+1;rank<steady_first;++rank)rhs_rank_original24(s,bank,rank);
    {
        RhsResident24 cache(s,first);
        auto*const rhs24=s.rhs.data();
        const auto*const records24=bank.bank.data();
        const auto record_stride24=bank.n,record_first24=bank.first;
        for(auto rank=steady_first;rank<steady_end;++rank){
            rhs_four_resident_soa24<0>(s,bank,rank,cache,rhs24,records24,record_stride24,record_first24);cache.dirty=true;
            CG_RHS_RESIDENT24_HOOK(1);
        }
    }
    for(auto rank=steady_end;rank<end+s.n-1;++rank)rhs_rank_original24(s,bank,rank);
}
