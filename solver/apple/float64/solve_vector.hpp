// SIMD across independent back-substitution targets. Each lane executes the
// scalar AddProduct sequence, including both ordered sums and final normalize.
template<class T> void solve_update(State<T>&s,T alpha,std::size_t i,std::size_t j){
    constexpr auto W=Format<T>::solve_group;
    T av[W],hv[W],lv[W];
    for(std::size_t k=0;k<W;++k){av[k]=s.cell(i+k,j);hv[k]=s.rhs[i+k].high;lv[k]=s.rhs[i+k].low;}
    if constexpr(sizeof(T)==4){
        auto a=vdupq_n_f32(alpha),w=vld1q_f32(av),v=vld1q_f32(hv),p=vmulq_f32(a,w);
        auto pe=vfmaq_f32(vnegq_f32(p),a,w),sum=vaddq_f32(v,p);
        auto first=vcgeq_f32(vabsq_f32(v),vabsq_f32(p));
        auto se=vsubq_f32(vbslq_f32(first,p,v),vsubq_f32(sum,vbslq_f32(first,v,p)));
        auto corr=vaddq_f32(vaddq_f32(pe,se),vld1q_f32(lv));
        auto result=vaddq_f32(sum,corr);auto choose=vcgeq_f32(vabsq_f32(sum),vabsq_f32(corr));
        auto tail=vsubq_f32(vbslq_f32(choose,corr,sum),vsubq_f32(result,vbslq_f32(choose,sum,corr)));
        vst1q_f32(hv,result);vst1q_f32(lv,tail);
    }else{
        auto a=vdupq_n_f64(alpha),w=vld1q_f64(av),v=vld1q_f64(hv),p=vmulq_f64(a,w);
        auto pe=vfmaq_f64(vnegq_f64(p),a,w),sum=vaddq_f64(v,p);
        auto first=vcgeq_f64(vabsq_f64(v),vabsq_f64(p));
        auto se=vsubq_f64(vbslq_f64(first,p,v),vsubq_f64(sum,vbslq_f64(first,v,p)));
        auto corr=vaddq_f64(vaddq_f64(pe,se),vld1q_f64(lv));
        auto result=vaddq_f64(sum,corr);auto choose=vcgeq_f64(vabsq_f64(sum),vabsq_f64(corr));
        auto tail=vsubq_f64(vbslq_f64(choose,corr,sum),vsubq_f64(result,vbslq_f64(choose,sum,corr)));
        vst1q_f64(hv,result);vst1q_f64(lv,tail);
    }
    for(std::size_t k=0;k<W;++k)s.rhs[i+k]={hv[k],lv[k]};
}
