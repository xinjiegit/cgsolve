#pragma once
#ifndef CG_RESIDENT_TOP23_HOOK
#define CG_RESIDENT_TOP23_HOOK(event) ((void)0)
#endif
struct ResidentTop23 {
 State<float>&s;const std::size_t first;
 float32x4_t high[2],low[2],weight[2];bool dirty=false;
 explicit ResidentTop23(State<float>&ss,std::size_t f):s(ss),first(f){reload();}
 __attribute__((always_inline)) inline void reload(){
  float h[8];for(std::size_t k=0;k<8;++k)h[k]=s.cell(first+k,first+k);
  for(std::size_t k=0;k<2;++k){high[k]=vld1q_f32(h+4*k);low[k]=vld1q_f32(s.diagonal_low.data()+first+4*k);weight[k]=vld1q_f32(s.weight.data()+first+4*k);}
  dirty=false;CG_RESIDENT_TOP23_HOOK(5);
 }
 __attribute__((always_inline)) inline void flush()noexcept{
  if(!dirty)return;
  for(std::size_t k=0;k<2;++k){vst1q_f32(s.diagonal_low.data()+first+4*k,low[k]);vst1q_f32(s.weight.data()+first+4*k,weight[k]);}
  dirty=false;CG_RESIDENT_TOP23_HOOK(4);
 }
 __attribute__((always_inline)) inline void update(const float*hi,const float*lo,const float*wt){
  for(std::size_t k=0;k<2;++k){high[k]=vld1q_f32(hi+4*k);low[k]=vld1q_f32(lo+4*k);weight[k]=vld1q_f32(wt+4*k);}
  dirty=true;
 }
 __attribute__((always_inline)) ~ResidentTop23()noexcept{flush();}
};

#pragma once
template<std::size_t Offset>
__attribute__((always_inline)) inline void gen_resident_apply23(State<float>&s,
 std::size_t p,std::size_t i,std::size_t end,float*tile,float alpha,float beta){
 constexpr std::size_t col=Offset+1;
 if constexpr(col<16){
  auto*v=tile+p*16,*w=tile+i*16;
  const uint32x4_t indices={0,1,2,3};
  #pragma clang loop unroll(full)
  for(std::size_t k=col&~std::size_t(3);k<16;k+=4){
   auto a=vld1q_f32(v+k),b=vld1q_f32(w+k);
   auto aa=vfmaq_n_f32(a,b,alpha),bb=vfmaq_n_f32(b,a,-beta);
   auto mask=vcgeq_u32(vaddq_u32(indices,vdupq_n_u32(k)),vdupq_n_u32(col));
   vst1q_f32(v+k,vbslq_f32(mask,aa,a));vst1q_f32(w+k,vbslq_f32(mask,bb,b));
  }
 }
}
#ifndef CG_PARAMS_VECTOR23_HOOK
#define CG_PARAMS_VECTOR23_HOOK() ((void)0)
#endif
using ParamsVectorLayout23=PanelRecords<float>::Params;
static_assert(std::is_trivially_copyable_v<ParamsVectorLayout23> && std::is_standard_layout_v<ParamsVectorLayout23>);
static_assert(sizeof(ParamsVectorLayout23)==16 && sizeof(float)==4 && sizeof(std::int16_t)==2 && sizeof(Form)==1);
static_assert(offsetof(ParamsVectorLayout23,alpha)==0 && offsetof(ParamsVectorLayout23,beta)==4);
static_assert(offsetof(ParamsVectorLayout23,top_shift)==8 && offsetof(ParamsVectorLayout23,bottom_shift)==10 && offsetof(ParamsVectorLayout23,form)==12);
static_assert(std::endian::native==std::endian::little && static_cast<unsigned>(Form::ordinary)==1);
static_assert(sizeof(uint32x4_t)==16 && sizeof(std::uint32_t)==4);
__attribute__((always_inline)) inline void gen_params_vector_store23(ParamsVectorLayout23&record,float alpha,float beta)noexcept{
 const uint32x4_t words={std::bit_cast<std::uint32_t>(alpha),std::bit_cast<std::uint32_t>(beta),0u,1u};
 std::memcpy(&record,&words,sizeof(words));
 CG_PARAMS_VECTOR23_HOOK();
}
template<std::size_t Half,std::size_t K=0>
__attribute__((always_inline)) inline void gen_resident_lane23(State<float>&s,
 std::size_t j,std::size_t rank,std::size_t end,std::size_t first,
 PanelRecords<float>&columns,float*tile,const float*alpha,const float*beta,
 const float*top_weight,const float*bottom_weight,const float*hi,const float*lo){
 const auto p=j+K,i=rank-p;
 s.weight[i]=bottom_weight[K];
 gen_resident_apply23<Half+K>(s,p,i,end,tile,alpha[K],beta[K]);
 tile[p*16+Half+K]=hi[K];tile[i*16+Half+K]=0.f;
 gen_params_vector_store23(columns.bank[(p-first)*s.n+i],alpha[K],beta[K]);
 if constexpr(K+1<8)gen_resident_lane23<Half,K+1>(s,j,rank,end,first,columns,tile,
  alpha,beta,top_weight,bottom_weight,hi,lo);
}

#pragma once
#ifndef CG_RESIDENT_TOP23_HOOK
#define CG_RESIDENT_TOP23_HOOK(event) ((void)0)
#endif
template<std::size_t Half>
__attribute__((always_inline)) inline bool gen_resident_finish23(State<float>&s,
 std::size_t j,std::size_t rank,std::size_t end,std::size_t first,
 PanelRecords<float>&columns,float*tile,const float*alpha,const float*beta,
 const float*top_weight,const float*bottom_weight,const float*hi,const float*lo,
 const std::uint32_t*forms){
 static_assert(Half==0||Half==8);
 if(end<16||end%16||j<end-16||j+8>end||rank<j+7||rank-(j+7)<end)return false;
 const float limit=encode_power_of_two(1.f,Format<float>::weight_limit);
 const auto bound23=vdupq_n_f32(limit);
 auto good023=vandq_u32(vmvnq_u32(vceqq_u32(vld1q_u32(forms),vdupq_n_u32(0))),
   vandq_u32(vcleq_f32(vld1q_f32(top_weight),bound23),vcleq_f32(vld1q_f32(bottom_weight),bound23)));
 auto good123=vandq_u32(vmvnq_u32(vceqq_u32(vld1q_u32(forms+4),vdupq_n_u32(0))),
   vandq_u32(vcleq_f32(vld1q_f32(top_weight+4),bound23),vcleq_f32(vld1q_f32(bottom_weight+4),bound23)));
 if(vminvq_u32(vandq_u32(good023,good123))==0)return false;
#ifdef CG_GEN_FINALIZE_TEST_HOOK
 CG_GEN_FINALIZE_TEST_HOOK(8,j,rank,end);
#endif
 gen_resident_lane23<Half>(s,j,rank,end,first,columns,tile,alpha,beta,top_weight,bottom_weight,hi,lo);
 return true;
}
