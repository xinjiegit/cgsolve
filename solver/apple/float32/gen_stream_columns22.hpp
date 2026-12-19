#pragma once
template<std::size_t Offset>
__attribute__((always_inline)) inline void gen_stream_apply22(State<float>&s,
 std::size_t p,std::size_t i,std::size_t end,float alpha,float beta){
 constexpr std::size_t col=Offset+1;
 if constexpr(col<16){
  auto*v=&s.cell(p,end-16),*w=&s.cell(i,end-16);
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
template<std::size_t Half,std::size_t K=0>
__attribute__((always_inline)) inline void gen_stream_finish22(State<float>&s,
 std::size_t j,std::size_t rank,std::size_t end,std::size_t first,
 PanelRecords<float>&columns,const float*alpha,const float*beta,
 const float*top_weight,const float*bottom_weight,const float*hi,const float*lo){
 const auto p=j+K,i=rank-p;
 s.weight[p]=top_weight[K];s.weight[i]=bottom_weight[K];
 gen_stream_apply22<Half+K>(s,p,i,end,alpha[K],beta[K]);
 s.cell(p,p)=hi[K];s.diagonal_low[p]=lo[K];s.cell(i,p)=0.f;
 columns.bank[(p-first)*s.n+i]=PanelRecords<float>::Params{
  alpha[K],beta[K],0,0,Form::ordinary};
 if constexpr(K+1<8)gen_stream_finish22<Half,K+1>(s,j,rank,end,first,columns,
  alpha,beta,top_weight,bottom_weight,hi,lo);
}
