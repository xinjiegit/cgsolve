// Exact transpositions: no floating-point arithmetic or changes of word values.
template<class T> inline void transpose_square(const T*const*src,T*const*dst){
    if constexpr(sizeof(T)==4){
        auto a=vtrnq_f32(vld1q_f32(src[0]),vld1q_f32(src[1]));
        auto b=vtrnq_f32(vld1q_f32(src[2]),vld1q_f32(src[3]));
        vst1q_f32(dst[0],vcombine_f32(vget_low_f32(a.val[0]),vget_low_f32(b.val[0])));
        vst1q_f32(dst[1],vcombine_f32(vget_low_f32(a.val[1]),vget_low_f32(b.val[1])));
        vst1q_f32(dst[2],vcombine_f32(vget_high_f32(a.val[0]),vget_high_f32(b.val[0])));
        vst1q_f32(dst[3],vcombine_f32(vget_high_f32(a.val[1]),vget_high_f32(b.val[1])));
    }else{
        auto a=vld1q_f64(src[0]),b=vld1q_f64(src[1]);
        vst1q_f64(dst[0],vtrn1q_f64(a,b));vst1q_f64(dst[1],vtrn2q_f64(a,b));
    }
}
template<class T> int copy_matrix(State<T>&s,const T*A,std::size_t lda){
    constexpr std::size_t C=sizeof(T)==4?4:2;
    for(std::size_t jj=0;jj<s.n;jj+=16)for(std::size_t ii=0;ii<s.n;ii+=64){
        const auto je=std::min(s.n,jj+16),ie=std::min(s.n,ii+64);
        for(auto j=jj;j<je;j+=C)for(auto i=ii;i<ie;i+=C){
            if(i+C<=ie&&j+C<=je&&s.input_shift==0){
                const T*src[C];T*dst[C];
                for(std::size_t c=0;c<C;++c){src[c]=A+i+s.permutation[j+c]*lda;dst[c]=&s.cell(i+c,j);}
                transpose_square(src,dst);
            }else for(auto k=j;k<std::min(je,j+C);++k)for(auto r=i;r<std::min(ie,i+C);++r){
                const T v=A[r+s.permutation[k]*lda];
                if(s.input_shift==0)s.cell(r,k)=v;
                else if(!exact_input_scale(v,s.input_shift,s.cell(r,k)))return -3;
            }
        }
    }
    return 0;
}
// The caller owns this tile exclusively. Only word moves/transpositions occur:
// input_shift==0 and the immutable column permutation were fixed before launch.
template<class T> void copy_unscaled_input_tile(State<T>& s,const T* A,
                                                std::size_t lda,std::size_t jj) noexcept {
    constexpr std::size_t C=sizeof(T)==4?4:2;
    for(std::size_t ii=0;ii<s.n;ii+=64){
        const auto je=std::min(s.n,jj+16),ie=std::min(s.n,ii+64);
        for(auto j=jj;j<je;j+=C)for(auto i=ii;i<ie;i+=C){
            if(i+C<=ie&&j+C<=je){
                const T*src[C];T*dst[C];
                for(std::size_t c=0;c<C;++c){src[c]=A+i+s.permutation[j+c]*lda;dst[c]=&s.cell(i+c,j);}
                transpose_square(src,dst);
            }else for(auto k=j;k<std::min(je,j+C);++k)for(auto r=i;r<std::min(ie,i+C);++r)
                s.cell(r,k)=A[r+s.permutation[k]*lda];
        }
    }
}

template<class T> void export_factor(State<T>&s,T*factor,std::size_t ld){
    constexpr std::size_t C=sizeof(T)==4?4:2;
    for(std::size_t jj=0;jj<s.n;jj+=16)for(std::size_t ii=0;ii<s.n;ii+=64){
        const auto je=std::min(s.n,jj+16),ie=std::min(s.n,ii+64);
        for(auto j=jj;j<je;j+=C)for(auto i=ii;i<ie;i+=C){
            if(i+C<=ie&&j+C<=je&&i+C-1<=j){
                const T*src[C];T*dst[C];
                for(std::size_t c=0;c<C;++c){src[c]=&s.cell(i+c,j);dst[c]=factor+i+(j+c)*ld;}
                transpose_square(src,dst);
            }else for(auto k=j;k<std::min(je,j+C);++k)for(auto r=i;r<std::min(ie,i+C);++r)
                factor[r+k*ld]=r<=k?s.cell(r,k):T{0};
        }
    }
}
template<class T> UInt<T> largest_input(const T*A,std::size_t n,std::size_t ld){
    UInt<T> largest=0;
    if constexpr(sizeof(T)==4){
        auto maximum=vdupq_n_u32(0),mask=vdupq_n_u32(~sign_mask<T>);
        for(std::size_t j=0;j<n;++j){std::size_t i=0;const T*col=A+j*ld;
            for(;i+4<=n;i+=4)maximum=vmaxq_u32(maximum,vandq_u32(vreinterpretq_u32_f32(vld1q_f32(col+i)),mask));
            for(;i<n;++i)largest=std::max(largest,bits(col[i])&~sign_mask<T>);
        }
        return std::max(largest,vmaxvq_u32(maximum));
    }else{
        auto maximum=vdupq_n_u64(0),mask=vdupq_n_u64(~sign_mask<T>);
        for(std::size_t j=0;j<n;++j){std::size_t i=0;const T*col=A+j*ld;
            for(;i+2<=n;i+=2){auto v=vandq_u64(vreinterpretq_u64_f64(vld1q_f64(col+i)),mask);
                maximum=vbslq_u64(vcgtq_u64(v,maximum),v,maximum);}
            for(;i<n;++i)largest=std::max(largest,bits(col[i])&~sign_mask<T>);
        }
        return std::max(largest,std::max(vgetq_lane_u64(maximum,0),vgetq_lane_u64(maximum,1)));
    }
}
// Same sixteen independent FMA streams and same final tree as the scalar code.
template<class T> void column_streams(const T*col,std::size_t n,std::array<T,16>&streams){
    std::size_t i=0;
    if constexpr(sizeof(T)==4){
        auto a=vdupq_n_f32(0),b=a,c=a,d=a;
        for(;i+16<=n;i+=16){auto x=vld1q_f32(col+i),y=vld1q_f32(col+i+4),z=vld1q_f32(col+i+8),w=vld1q_f32(col+i+12);
            a=vfmaq_f32(a,x,x);b=vfmaq_f32(b,y,y);c=vfmaq_f32(c,z,z);d=vfmaq_f32(d,w,w);}
        vst1q_f32(streams.data(),a);vst1q_f32(streams.data()+4,b);vst1q_f32(streams.data()+8,c);vst1q_f32(streams.data()+12,d);
    }else{
        float64x2_t a[8];for(auto&v:a)v=vdupq_n_f64(0);
        for(;i+16<=n;i+=16)for(std::size_t k=0;k<8;++k){auto x=vld1q_f64(col+i+2*k);a[k]=vfmaq_f64(a[k],x,x);}
        for(std::size_t k=0;k<8;++k)vst1q_f64(streams.data()+2*k,a[k]);
    }
    for(;i<n;++i)streams[i%16]=fma(col[i],col[i],streams[i%16]);
}
