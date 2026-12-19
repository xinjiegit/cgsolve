#include "panel_update.hpp"
#include "gen_finalize.hpp"
// Rotations with equal j+i operate on disjoint row pairs. Each lane follows
// exactly the scalar generate arithmetic, including corrected divisions.
inline void generate_rank_scalar(State<float>&s,std::size_t j,std::size_t i,std::size_t end,
                                 PanelRecords<float>& records){
    const auto r=generate(s.cell(j,j),s.diagonal_low[j],s.cell(i,j),s.weight[j],s.weight[i]);
    if(r.form==Form::identity){
        if(records.streamed22)records.bank[(j-records.first)*s.n+i]=PanelRecords<float>::Params{};
        return;
    }
    s.weight[j]=r.top_weight;s.weight[i]=r.bottom_weight;
    RecordedGate<float> rec{j,i,r};apply_panel(s,rec,j+1,end);
    s.cell(j,j)=r.pivot.high;s.diagonal_low[j]=r.pivot.low;s.cell(i,j)=0.f;
    if(r.top_shift){s.cell(j,j)=encode_power_of_two(s.cell(j,j),r.top_shift);s.diagonal_low[j]=encode_power_of_two(s.diagonal_low[j],r.top_shift);}
    records.bank[(j-records.first)*s.n+i]=rec.gate;
}
inline std::pair<float32x4_t,float32x4_t> rank_fast_sum(float32x4_t a,float32x4_t b){
    auto s=vaddq_f32(a,b);auto mask=vcgeq_f32(vabsq_f32(a),vabsq_f32(b));
    auto big=vbslq_f32(mask,a,b),small=vbslq_f32(mask,b,a);
    return {s,vsubq_f32(small,vsubq_f32(s,big))};
}
inline void generate_rank4(State<float>&s,std::size_t j,std::size_t rank,std::size_t end,std::size_t first,
                           PanelRecords<float>& columns){
    float aa[4],ll[4],zz[4],ff[4],gg[4];bool active=true;
    for(std::size_t k=0;k<4;++k){auto p=j+k,i=rank-p;aa[k]=s.cell(p,p);ll[k]=s.diagonal_low[p];zz[k]=s.cell(i,p);ff[k]=s.weight[p];gg[k]=s.weight[i];active&=zz[k]!=0.f;}
    if(!active){for(std::size_t k=0;k<4;++k)generate_rank_scalar(s,j+k,rank-j-k,end,columns);return;}
    auto a=vld1q_f32(aa),ell=vld1q_f32(ll),z=vld1q_f32(zz),f=vld1q_f32(ff),g=vld1q_f32(gg),zero=vdupq_n_f32(0.f);
    auto ordinary=vandq_u32(vmvnq_u32(vceqq_f32(a,zero)),vcgeq_f32(vabsq_f32(a),vabsq_f32(z)));
    auto den=vbslq_f32(ordinary,a,z),dl=vbslq_f32(ordinary,ell,zero),num=vbslq_f32(ordinary,z,a),nl=vbslq_f32(ordinary,zero,ell);
    auto q0=vdivq_f32(num,den);
    auto residual=vfmaq_f32(num,vnegq_f32(q0),den),tail=vfmaq_f32(nl,vnegq_f32(q0),dl);
    auto beta=vaddq_f32(q0,vdivq_f32(vaddq_f32(residual,tail),den));
    auto ft=vbslq_f32(ordinary,f,g),gt=vbslq_f32(ordinary,g,f);
    auto alpha=vmulq_f32(vdivq_f32(ft,gt),beta),h=vfmaq_f32(vdupq_n_f32(1.f),alpha,beta);
    auto fn=vmulq_f32(ft,h),gn=vmulq_f32(gt,h);
    // correct(alpha, {num,nl}, {den,dl}), with two fast sums.
    auto ph=vmulq_f32(alpha,num),pl=vfmaq_f32(vnegq_f32(ph),alpha,num);
    auto ss=rank_fast_sum(den,ph);
    auto correction=vaddq_f32(vaddq_f32(pl,ss.second),vfmaq_f32(dl,alpha,nl));
    auto pivot=rank_fast_sum(ss.first,correction);
    float av[4],bv[4],fv[4],gv[4],hi[4],lo[4];std::uint32_t forms[4];
    vst1q_f32(av,alpha);vst1q_f32(bv,beta);vst1q_f32(fv,fn);vst1q_f32(gv,gn);vst1q_f32(hi,pivot.first);vst1q_f32(lo,pivot.second);vst1q_u32(forms,ordinary);
    if(gen_finalize_ordinary_batch<4>(s,j,rank,end,first,columns,
                                           av,bv,fv,gv,hi,lo,forms))return;
    for(std::size_t k=0;k<4;++k){
        auto p=j+k,i=rank-p;const auto top=maintain_weight(fv[k]),bottom=maintain_weight(gv[k]);
        Gate<float> r{forms[k]?Form::ordinary:Form::exchanged,av[k],bv[k],top.row_shift,bottom.row_shift,top.weight,bottom.weight,{hi[k],lo[k]}};
        s.weight[p]=r.top_weight;s.weight[i]=r.bottom_weight;
        RecordedGate<float> rec{p,i,r};apply_panel(s,rec,p+1,end);
        s.cell(p,p)=r.pivot.high;s.diagonal_low[p]=r.pivot.low;s.cell(i,p)=0.f;
        if(r.top_shift){s.cell(p,p)=encode_power_of_two(s.cell(p,p),r.top_shift);s.diagonal_low[p]=encode_power_of_two(s.diagonal_low[p],r.top_shift);}
        columns.bank[(p-first)*s.n+i]=rec.gate;
    }
}
inline void generate_batch_rank8(State<float>&s,std::size_t j,std::size_t rank,std::size_t end,std::size_t first,
                           PanelRecords<float>& columns){
    float aa[8],ll[8],zz[8],ff[8],gg[8];bool active=true;
    for(std::size_t k=0;k<8;++k){auto p=j+k,i=rank-p;aa[k]=s.cell(p,p);ll[k]=s.diagonal_low[p];zz[k]=s.cell(i,p);ff[k]=s.weight[p];gg[k]=s.weight[i];active&=zz[k]!=0.f;}
    if(!active){generate_rank4(s,j,rank,end,first,columns);generate_rank4(s,j+4,rank,end,first,columns);return;}
    float av[8],bv[8],fv[8],gv[8],hi[8],lo[8];std::uint32_t forms[8];
    #pragma clang loop unroll(full)
    for(size_t offset=0;offset<8;offset+=4){
    auto a=vld1q_f32(aa+offset),ell=vld1q_f32(ll+offset),z=vld1q_f32(zz+offset),f=vld1q_f32(ff+offset),g=vld1q_f32(gg+offset),zero=vdupq_n_f32(0.f);
    auto ordinary=vandq_u32(vmvnq_u32(vceqq_f32(a,zero)),vcgeq_f32(vabsq_f32(a),vabsq_f32(z)));
    auto den=vbslq_f32(ordinary,a,z),dl=vbslq_f32(ordinary,ell,zero),num=vbslq_f32(ordinary,z,a),nl=vbslq_f32(ordinary,zero,ell);
    auto q0=vdivq_f32(num,den);
    auto residual=vfmaq_f32(num,vnegq_f32(q0),den),tail=vfmaq_f32(nl,vnegq_f32(q0),dl);
    auto beta=vaddq_f32(q0,vdivq_f32(vaddq_f32(residual,tail),den));
    auto ft=vbslq_f32(ordinary,f,g),gt=vbslq_f32(ordinary,g,f);
    auto alpha=vmulq_f32(vdivq_f32(ft,gt),beta),h=vfmaq_f32(vdupq_n_f32(1.f),alpha,beta);
    auto fn=vmulq_f32(ft,h),gn=vmulq_f32(gt,h);
    // correct(alpha, {num,nl}, {den,dl}), with two fast sums.
    auto ph=vmulq_f32(alpha,num),pl=vfmaq_f32(vnegq_f32(ph),alpha,num);
    auto ss=rank_fast_sum(den,ph);
    auto correction=vaddq_f32(vaddq_f32(pl,ss.second),vfmaq_f32(dl,alpha,nl));
    auto pivot=rank_fast_sum(ss.first,correction);

    vst1q_f32(av+offset,alpha);vst1q_f32(bv+offset,beta);vst1q_f32(fv+offset,fn);vst1q_f32(gv+offset,gn);vst1q_f32(hi+offset,pivot.first);vst1q_f32(lo+offset,pivot.second);vst1q_u32(forms+offset,ordinary);
    }
    if(gen_finalize_ordinary_batch<8>(s,j,rank,end,first,columns,
                                           av,bv,fv,gv,hi,lo,forms))return;
    for(std::size_t k=0;k<8;++k){
        auto p=j+k,i=rank-p;const auto top=maintain_weight(fv[k]),bottom=maintain_weight(gv[k]);
        Gate<float> r{forms[k]?Form::ordinary:Form::exchanged,av[k],bv[k],top.row_shift,bottom.row_shift,top.weight,bottom.weight,{hi[k],lo[k]}};
        s.weight[p]=r.top_weight;s.weight[i]=r.bottom_weight;
        RecordedGate<float> rec{p,i,r};apply_panel(s,rec,p+1,end);
        s.cell(p,p)=r.pivot.high;s.diagonal_low[p]=r.pivot.low;s.cell(i,p)=0.f;
        if(r.top_shift){s.cell(p,p)=encode_power_of_two(s.cell(p,p),r.top_shift);s.diagonal_low[p]=encode_power_of_two(s.diagonal_low[p],r.top_shift);}
        columns.bank[(p-first)*s.n+i]=rec.gate;
    }
}
#include "gen_resident_top23.hpp"
template<std::size_t Half> __attribute__((always_inline)) inline void generate_resident_rank8_23(State<float>&s,std::size_t rank,
                           PanelRecords<float>&columns,float*tile,ResidentTop23&cache){
    static_assert(Half==0||Half==8);
    const auto first=columns.first,j=first+Half,end=columns.end;
    CG_RESIDENT_TOP23_HOOK(0);
    float zz[8],gg[8];bool active=true;
    for(std::size_t k=0;k<8;++k){auto p=j+k,i=rank-p;zz[k]=tile[i*16+Half+k];gg[k]=s.weight[i];active&=zz[k]!=0.f;}
    if(!active){CG_RESIDENT_TOP23_HOOK(1);cache.flush();generate_rank4(s,j,rank,end,first,columns);generate_rank4(s,j+4,rank,end,first,columns);cache.reload();return;}
    float av[8],bv[8],fv[8],gv[8],hi[8],lo[8];std::uint32_t forms[8];
    #pragma clang loop unroll(full)
    for(size_t offset=0;offset<8;offset+=4){
    auto a=cache.high[offset/4],ell=cache.low[offset/4],z=vld1q_f32(zz+offset),f=cache.weight[offset/4],g=vld1q_f32(gg+offset),zero=vdupq_n_f32(0.f);
    auto ordinary=vandq_u32(vmvnq_u32(vceqq_f32(a,zero)),vcgeq_f32(vabsq_f32(a),vabsq_f32(z)));
    auto den=vbslq_f32(ordinary,a,z),dl=vbslq_f32(ordinary,ell,zero),num=vbslq_f32(ordinary,z,a),nl=vbslq_f32(ordinary,zero,ell);
    auto q0=vdivq_f32(num,den);
    auto residual=vfmaq_f32(num,vnegq_f32(q0),den),tail=vfmaq_f32(nl,vnegq_f32(q0),dl);
    auto beta=vaddq_f32(q0,vdivq_f32(vaddq_f32(residual,tail),den));
    auto ft=vbslq_f32(ordinary,f,g),gt=vbslq_f32(ordinary,g,f);
    auto alpha=vmulq_f32(vdivq_f32(ft,gt),beta),h=vfmaq_f32(vdupq_n_f32(1.f),alpha,beta);
    auto fn=vmulq_f32(ft,h),gn=vmulq_f32(gt,h);
    // correct(alpha, {num,nl}, {den,dl}), with two fast sums.
    auto ph=vmulq_f32(alpha,num),pl=vfmaq_f32(vnegq_f32(ph),alpha,num);
    auto ss=rank_fast_sum(den,ph);
    auto correction=vaddq_f32(vaddq_f32(pl,ss.second),vfmaq_f32(dl,alpha,nl));
    auto pivot=rank_fast_sum(ss.first,correction);

    vst1q_f32(av+offset,alpha);vst1q_f32(bv+offset,beta);vst1q_f32(fv+offset,fn);vst1q_f32(gv+offset,gn);vst1q_f32(hi+offset,pivot.first);vst1q_f32(lo+offset,pivot.second);vst1q_u32(forms+offset,ordinary);
    }
    if(gen_resident_finish23<Half>(s,j,rank,end,first,columns,tile,
                                           av,bv,fv,gv,hi,lo,forms)){CG_RESIDENT_TOP23_HOOK(2);cache.update(hi,lo,fv);return;}
    CG_RESIDENT_TOP23_HOOK(3);
    for(std::size_t k=0;k<8;++k){
        auto p=j+k,i=rank-p;const auto top=maintain_weight(fv[k]),bottom=maintain_weight(gv[k]);
        Gate<float> r{forms[k]?Form::ordinary:Form::exchanged,av[k],bv[k],top.row_shift,bottom.row_shift,top.weight,bottom.weight,{hi[k],lo[k]}};
        s.weight[p]=r.top_weight;s.weight[i]=r.bottom_weight;
        RecordedGate<float> rec{p,i,r};apply_panel(s,rec,p+1,end);
        s.cell(p,p)=r.pivot.high;s.diagonal_low[p]=r.pivot.low;s.cell(i,p)=0.f;
        if(r.top_shift){s.cell(p,p)=encode_power_of_two(s.cell(p,p),r.top_shift);s.diagonal_low[p]=encode_power_of_two(s.diagonal_low[p],r.top_shift);}
        columns.bank[(p-first)*s.n+i]=rec.gate;
    }
    cache.reload();
}
// Same gate DAG, restricted to a contiguous eight-pivot domain.
inline int generate_stream_half22(State<float>&s,std::size_t first,std::size_t stop,
                                 std::size_t end,PanelRecords<float>&columns){
    if(stop-first==8&&s.n-first>=16){
        const auto steady_first=2*first+15,steady_end=first+s.n;
        for(std::size_t rank=2*first+1;rank<steady_first;++rank){
        auto j=std::max(first,rank>=s.n?rank-s.n+1:0),last=std::min(stop,(rank+1)/2);
        for(;j+4<=last;j+=4)generate_rank4(s,j,rank,end,columns.first,columns);
        for(;j<last;++j)generate_rank_scalar(s,j,rank-j,end,columns);
        }
        auto*const fixed_tile23=&s.cell(0,columns.first);
        if(first==columns.first){
            ResidentTop23 resident23(s,first);
            for(auto rank=steady_first;rank<steady_end;++rank)
                generate_resident_rank8_23<0>(s,rank,columns,fixed_tile23,resident23);
        }else if(first==columns.first+8){
            ResidentTop23 resident23(s,first);
            for(auto rank=steady_first;rank<steady_end;++rank)
                generate_resident_rank8_23<8>(s,rank,columns,fixed_tile23,resident23);
        }else{
            for(auto rank=steady_first;rank<steady_end;++rank)
                generate_batch_rank8(s,first,rank,end,columns.first,columns);
        }
        for(auto rank=steady_end;rank<stop+s.n-1;++rank){
        auto j=std::max(first,rank>=s.n?rank-s.n+1:0),last=std::min(stop,(rank+1)/2);
        for(;j+4<=last;j+=4)generate_rank4(s,j,rank,end,columns.first,columns);
        for(;j<last;++j)generate_rank_scalar(s,j,rank-j,end,columns);
        }
    }else{
    for(std::size_t rank=2*first+1;rank<stop+s.n-1;++rank){
        auto j=std::max(first,rank>=s.n?rank-s.n+1:0),last=std::min(stop,(rank+1)/2);
        for(;j+8<=last;j+=8)generate_batch_rank8(s,j,rank,end,columns.first,columns);
        for(;j+4<=last;j+=4)generate_rank4(s,j,rank,end,columns.first,columns);
        for(;j<last;++j)generate_rank_scalar(s,j,rank-j,end,columns);
    }
    }
    for(auto j=first;j<stop;++j)if(!finite(s.cell(j,j)))return int(j+1);
    return 0;
}

inline int generate_rank_panel(State<float>&s,std::size_t first,std::size_t end,
                               PanelRecords<float>&columns){
    for(std::size_t rank=2*first+1;rank<end+s.n-1;++rank){
        auto j=std::max(first,rank>=s.n?rank-s.n+1:0),last=std::min(end,(rank+1)/2);
        for(;j+8<=last;j+=8)generate_batch_rank8(s,j,rank,end,first,columns);
        for(;j+4<=last;j+=4)generate_rank4(s,j,rank,end,first,columns);
        for(;j<last;++j)generate_rank_scalar(s,j,rank-j,end,columns);
    }
    for(auto j=first;j<end;++j)if(!finite(s.cell(j,j)))return int(j+1);
    return 0;
}


// Rotations with equal j+i operate on disjoint row pairs. Each lane follows
// exactly the scalar generate arithmetic, including corrected divisions.
inline void generate_rank_scalar(State<double>&s,std::size_t j,std::size_t i,std::size_t end,
                                 PanelRecords<double>& records){
    const auto r=generate(s.cell(j,j),s.diagonal_low[j],s.cell(i,j),s.weight[j],s.weight[i]);
    if(r.form==Form::identity)return;
    s.weight[j]=r.top_weight;s.weight[i]=r.bottom_weight;
    RecordedGate<double> rec{j,i,r};apply_panel(s,rec,j+1,end);
    s.cell(j,j)=r.pivot.high;s.diagonal_low[j]=r.pivot.low;s.cell(i,j)=0.0;
    if(r.top_shift){s.cell(j,j)=encode_power_of_two(s.cell(j,j),r.top_shift);s.diagonal_low[j]=encode_power_of_two(s.diagonal_low[j],r.top_shift);}
    records.bank[(j-records.first)*s.n+i]=rec.gate;
}
inline std::pair<float64x2_t,float64x2_t> rank_fast_sum(float64x2_t a,float64x2_t b){
    auto s=vaddq_f64(a,b);auto mask=vcgeq_f64(vabsq_f64(a),vabsq_f64(b));
    auto big=vbslq_f64(mask,a,b),small=vbslq_f64(mask,b,a);
    return {s,vsubq_f64(small,vsubq_f64(s,big))};
}
inline void generate_rank2(State<double>&s,std::size_t j,std::size_t rank,std::size_t end,std::size_t first,
                           PanelRecords<double>& columns){
    double aa[2],ll[2],zz[2],ff[2],gg[2];bool active=true;
    for(std::size_t k=0;k<2;++k){auto p=j+k,i=rank-p;aa[k]=s.cell(p,p);ll[k]=s.diagonal_low[p];zz[k]=s.cell(i,p);ff[k]=s.weight[p];gg[k]=s.weight[i];active&=zz[k]!=0.0;}
    if(!active){for(std::size_t k=0;k<2;++k)generate_rank_scalar(s,j+k,rank-j-k,end,columns);return;}
    auto a=vld1q_f64(aa),ell=vld1q_f64(ll),z=vld1q_f64(zz),f=vld1q_f64(ff),g=vld1q_f64(gg),zero=vdupq_n_f64(0.0);
    auto ordinary=vandq_u64(veorq_u64(vceqq_f64(a,zero),vdupq_n_u64(~std::uint64_t(0))),vcgeq_f64(vabsq_f64(a),vabsq_f64(z)));
    auto den=vbslq_f64(ordinary,a,z),dl=vbslq_f64(ordinary,ell,zero),num=vbslq_f64(ordinary,z,a),nl=vbslq_f64(ordinary,zero,ell);
    auto q0=vdivq_f64(num,den);
    auto residual=vfmaq_f64(num,vnegq_f64(q0),den),tail=vfmaq_f64(nl,vnegq_f64(q0),dl);
    auto beta=vaddq_f64(q0,vdivq_f64(vaddq_f64(residual,tail),den));
    auto ft=vbslq_f64(ordinary,f,g),gt=vbslq_f64(ordinary,g,f);
    auto alpha=vmulq_f64(vdivq_f64(ft,gt),beta),h=vfmaq_f64(vdupq_n_f64(1.0),alpha,beta);
    auto fn=vmulq_f64(ft,h),gn=vmulq_f64(gt,h);
    // correct(alpha, {num,nl}, {den,dl}), with two fast sums.
    auto ph=vmulq_f64(alpha,num),pl=vfmaq_f64(vnegq_f64(ph),alpha,num);
    auto ss=rank_fast_sum(den,ph);
    auto correction=vaddq_f64(vaddq_f64(pl,ss.second),vfmaq_f64(dl,alpha,nl));
    auto pivot=rank_fast_sum(ss.first,correction);
    double av[2],bv[2],fv[2],gv[2],hi[2],lo[2];std::uint64_t forms[2];
    vst1q_f64(av,alpha);vst1q_f64(bv,beta);vst1q_f64(fv,fn);vst1q_f64(gv,gn);vst1q_f64(hi,pivot.first);vst1q_f64(lo,pivot.second);vst1q_u64(forms,ordinary);
    if(gen_finalize_ordinary_batch<2>(s,j,rank,end,first,columns,
                                           av,bv,fv,gv,hi,lo,forms))return;
    for(std::size_t k=0;k<2;++k){
        auto p=j+k,i=rank-p;const auto top=maintain_weight(fv[k]),bottom=maintain_weight(gv[k]);
        Gate<double> r{forms[k]?Form::ordinary:Form::exchanged,av[k],bv[k],top.row_shift,bottom.row_shift,top.weight,bottom.weight,{hi[k],lo[k]}};
        s.weight[p]=r.top_weight;s.weight[i]=r.bottom_weight;
        RecordedGate<double> rec{p,i,r};apply_panel(s,rec,p+1,end);
        s.cell(p,p)=r.pivot.high;s.diagonal_low[p]=r.pivot.low;s.cell(i,p)=0.0;
        if(r.top_shift){s.cell(p,p)=encode_power_of_two(s.cell(p,p),r.top_shift);s.diagonal_low[p]=encode_power_of_two(s.diagonal_low[p],r.top_shift);}
        columns.bank[(p-first)*s.n+i]=rec.gate;
    }
}
inline void generate_batch_rank4(State<double>&s,std::size_t j,std::size_t rank,std::size_t end,std::size_t first,
                           PanelRecords<double>& columns){
    double aa[4],ll[4],zz[4],ff[4],gg[4];bool active=true;
    for(std::size_t k=0;k<4;++k){auto p=j+k,i=rank-p;aa[k]=s.cell(p,p);ll[k]=s.diagonal_low[p];zz[k]=s.cell(i,p);ff[k]=s.weight[p];gg[k]=s.weight[i];active&=zz[k]!=0.0;}
    if(!active){generate_rank2(s,j,rank,end,first,columns);generate_rank2(s,j+2,rank,end,first,columns);return;}
    double av[4],bv[4],fv[4],gv[4],hi[4],lo[4];std::uint64_t forms[4];
    #pragma clang loop unroll(full)
    for(size_t offset=0;offset<4;offset+=2){
    auto a=vld1q_f64(aa+offset),ell=vld1q_f64(ll+offset),z=vld1q_f64(zz+offset),f=vld1q_f64(ff+offset),g=vld1q_f64(gg+offset),zero=vdupq_n_f64(0.0);
    auto ordinary=vandq_u64(veorq_u64(vceqq_f64(a,zero),vdupq_n_u64(~std::uint64_t(0))),vcgeq_f64(vabsq_f64(a),vabsq_f64(z)));
    auto den=vbslq_f64(ordinary,a,z),dl=vbslq_f64(ordinary,ell,zero),num=vbslq_f64(ordinary,z,a),nl=vbslq_f64(ordinary,zero,ell);
    auto q0=vdivq_f64(num,den);
    auto residual=vfmaq_f64(num,vnegq_f64(q0),den),tail=vfmaq_f64(nl,vnegq_f64(q0),dl);
    auto beta=vaddq_f64(q0,vdivq_f64(vaddq_f64(residual,tail),den));
    auto ft=vbslq_f64(ordinary,f,g),gt=vbslq_f64(ordinary,g,f);
    auto alpha=vmulq_f64(vdivq_f64(ft,gt),beta),h=vfmaq_f64(vdupq_n_f64(1.0),alpha,beta);
    auto fn=vmulq_f64(ft,h),gn=vmulq_f64(gt,h);
    // correct(alpha, {num,nl}, {den,dl}), with two fast sums.
    auto ph=vmulq_f64(alpha,num),pl=vfmaq_f64(vnegq_f64(ph),alpha,num);
    auto ss=rank_fast_sum(den,ph);
    auto correction=vaddq_f64(vaddq_f64(pl,ss.second),vfmaq_f64(dl,alpha,nl));
    auto pivot=rank_fast_sum(ss.first,correction);

    vst1q_f64(av+offset,alpha);vst1q_f64(bv+offset,beta);vst1q_f64(fv+offset,fn);vst1q_f64(gv+offset,gn);vst1q_f64(hi+offset,pivot.first);vst1q_f64(lo+offset,pivot.second);vst1q_u64(forms+offset,ordinary);
    }
    if(gen_finalize_ordinary_batch<4>(s,j,rank,end,first,columns,
                                           av,bv,fv,gv,hi,lo,forms))return;
    for(std::size_t k=0;k<4;++k){
        auto p=j+k,i=rank-p;const auto top=maintain_weight(fv[k]),bottom=maintain_weight(gv[k]);
        Gate<double> r{forms[k]?Form::ordinary:Form::exchanged,av[k],bv[k],top.row_shift,bottom.row_shift,top.weight,bottom.weight,{hi[k],lo[k]}};
        s.weight[p]=r.top_weight;s.weight[i]=r.bottom_weight;
        RecordedGate<double> rec{p,i,r};apply_panel(s,rec,p+1,end);
        s.cell(p,p)=r.pivot.high;s.diagonal_low[p]=r.pivot.low;s.cell(i,p)=0.0;
        if(r.top_shift){s.cell(p,p)=encode_power_of_two(s.cell(p,p),r.top_shift);s.diagonal_low[p]=encode_power_of_two(s.diagonal_low[p],r.top_shift);}
        columns.bank[(p-first)*s.n+i]=rec.gate;
    }
}
inline int generate_rank_panel(State<double>&s,std::size_t first,std::size_t end,
                               PanelRecords<double>&columns){
    for(std::size_t rank=2*first+1;rank<end+s.n-1;++rank){
        auto j=std::max(first,rank>=s.n?rank-s.n+1:0),last=std::min(end,(rank+1)/2);
        for(;j+4<=last;j+=4)generate_batch_rank4(s,j,rank,end,first,columns);
        for(;j+2<=last;j+=2)generate_rank2(s,j,rank,end,first,columns);
        for(;j<last;++j)generate_rank_scalar(s,j,rank-j,end,columns);
    }
    for(auto j=first;j<end;++j)if(!finite(s.cell(j,j)))return int(j+1);
    return 0;
}
