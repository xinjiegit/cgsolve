inline void apply_panel(State<float>&s,const RecordedGate<float>&rec,std::size_t begin,std::size_t end){
    const auto&r=rec.gate;
    if(end%16||rec.i<end||r.top_shift||r.bottom_shift){apply_columns(s,rec,begin,end);return;}
    auto *v=&s.cell(rec.j,end-16),*w=&s.cell(rec.i,end-16);
    const auto col=begin%16;if(col==0)return;
    const uint32x4_t indices={0,1,2,3};
    for(auto k=col&~std::size_t(3);k<16;k+=4){
        auto a=vld1q_f32(v+k),b=vld1q_f32(w+k);float32x4_t aa,bb;
        if(r.form==Form::ordinary){aa=vfmaq_n_f32(a,b,r.alpha);bb=vfmaq_n_f32(b,a,-r.beta);}
        else{aa=vfmaq_n_f32(b,a,r.alpha);bb=vfmaq_n_f32(vnegq_f32(a),b,r.beta);}
        auto mask=vcgeq_u32(vaddq_u32(indices,vdupq_n_u32(k)),vdupq_n_u32(col));
        vst1q_f32(v+k,vbslq_f32(mask,aa,a));vst1q_f32(w+k,vbslq_f32(mask,bb,b));
    }
}
template<int J> inline void apply_panel_fixed(State<float>&s,const RecordedGate<float>&rec,std::size_t end){
    const auto&r=rec.gate;
    if(r.top_shift||r.bottom_shift){apply_columns(s,rec,rec.j+1,end);return;}
    auto*v=&s.cell(rec.j,end-16),*w=&s.cell(rec.i,end-16);
    const uint32x4_t indices={0,1,2,3};
    #pragma unroll
    for(int k=((J+1)/4)*4;k<16;k+=4){
        auto a=vld1q_f32(v+k),b=vld1q_f32(w+k);float32x4_t aa,bb;
        if(r.form==Form::ordinary){aa=vfmaq_n_f32(a,b,r.alpha);bb=vfmaq_n_f32(b,a,-r.beta);}
        else{aa=vfmaq_n_f32(b,a,r.alpha);bb=vfmaq_n_f32(vnegq_f32(a),b,r.beta);}
        auto mask=vcgeq_u32(vaddq_u32(indices,vdupq_n_u32(k)),vdupq_n_u32(J+1));
        vst1q_f32(v+k,vbslq_f32(mask,aa,a));vst1q_f32(w+k,vbslq_f32(mask,bb,b));
    }
}

inline void apply_panel(State<double>&s,const RecordedGate<double>&rec,std::size_t begin,std::size_t end){
    const auto&r=rec.gate;
    if(end%16||rec.i<end||r.top_shift||r.bottom_shift){apply_columns(s,rec,begin,end);return;}
    auto *v=&s.cell(rec.j,end-16),*w=&s.cell(rec.i,end-16);
    const auto col=begin%16;if(col==0)return;
    const uint64x2_t indices={0,1};
    for(auto k=col&~std::size_t(1);k<16;k+=2){
        auto a=vld1q_f64(v+k),b=vld1q_f64(w+k);float64x2_t aa,bb;
        if(r.form==Form::ordinary){aa=vfmaq_n_f64(a,b,r.alpha);bb=vfmaq_n_f64(b,a,-r.beta);}
        else{aa=vfmaq_n_f64(b,a,r.alpha);bb=vfmaq_n_f64(vnegq_f64(a),b,r.beta);}
        auto mask=vcgeq_u64(vaddq_u64(indices,vdupq_n_u64(k)),vdupq_n_u64(col));
        vst1q_f64(v+k,vbslq_f64(mask,aa,a));vst1q_f64(w+k,vbslq_f64(mask,bb,b));
    }
}
