
template<class T> UInt<T> largest_input_scores_columns(const T*A,std::size_t columns,std::size_t n,std::size_t ld,T*scores) {
    UInt<T> largest=0;
    // Values with E>preparation_limit cannot be used without rescaling.
    const UInt<T> ceiling=bits(encode_power_of_two(T(1),Format<T>::preparation_limit+1));
    for(std::size_t j=0;j<columns;++j) {
        const T*col=A+j*ld;
        std::array<T,16> streams{};
        std::size_t i=0;
        if constexpr(sizeof(T)==4) {
            auto maximum=vdupq_n_u32(0),mask=vdupq_n_u32(~sign_mask<T>),limit=vdupq_n_u32(ceiling);
            auto a=vdupq_n_f32(0),b=a,c=a,e=a;
            for(;i+16<=n;i+=16) {
                auto x=vld1q_f32(col+i),y=vld1q_f32(col+i+4),z=vld1q_f32(col+i+8),w=vld1q_f32(col+i+12);
                auto bx=vandq_u32(vreinterpretq_u32_f32(x),mask),by=vandq_u32(vreinterpretq_u32_f32(y),mask);
                auto bz=vandq_u32(vreinterpretq_u32_f32(z),mask),bw=vandq_u32(vreinterpretq_u32_f32(w),mask);
                maximum=vmaxq_u32(maximum,vmaxq_u32(vmaxq_u32(bx,by),vmaxq_u32(bz,bw)));
                x=vbslq_f32(vcltq_u32(bx,limit),x,vdupq_n_f32(0));y=vbslq_f32(vcltq_u32(by,limit),y,vdupq_n_f32(0));
                z=vbslq_f32(vcltq_u32(bz,limit),z,vdupq_n_f32(0));w=vbslq_f32(vcltq_u32(bw,limit),w,vdupq_n_f32(0));
                a=vfmaq_f32(a,x,x);b=vfmaq_f32(b,y,y);c=vfmaq_f32(c,z,z);e=vfmaq_f32(e,w,w);
            }
            largest=std::max(largest,vmaxvq_u32(maximum));
            vst1q_f32(streams.data(),a);vst1q_f32(streams.data()+4,b);vst1q_f32(streams.data()+8,c);vst1q_f32(streams.data()+12,e);
        } else {
            auto mask=vdupq_n_u64(~sign_mask<T>),limit=vdupq_n_u64(ceiling);
            float64x2_t a[8];uint64x2_t maximum[8];
            for(std::size_t k=0;k<8;++k){a[k]=vdupq_n_f64(0);maximum[k]=vdupq_n_u64(0);}
            for(;i+16<=n;i+=16)for(std::size_t k=0;k<8;++k){
                auto x=vld1q_f64(col+i+2*k);auto bx=vandq_u64(vreinterpretq_u64_f64(x),mask);
                maximum[k]=vbslq_u64(vcgtq_u64(bx,maximum[k]),bx,maximum[k]);
                x=vbslq_f64(vcltq_u64(bx,limit),x,vdupq_n_f64(0));
                a[k]=vfmaq_f64(a[k],x,x);
            }
            for(std::size_t k=0;k<8;++k){
                largest=std::max(largest,std::max(vgetq_lane_u64(maximum[k],0),vgetq_lane_u64(maximum[k],1)));
                vst1q_f64(streams.data()+2*k,a[k]);
            }
        }
        for(;i<n;++i){
            const auto magnitude=bits(col[i])&~sign_mask<T>;
            largest=std::max(largest,magnitude);
            const T x=magnitude<ceiling?col[i]:T(0);
            streams[i%16]=fma(x,x,streams[i%16]);
        }
        for(std::size_t width=8;width; width/=2)for(std::size_t k=0;k<width;++k)
            streams[k]=add(streams[2*k],streams[2*k+1]);
        scores[j]=streams[0];
    }
    return largest;
}


// The same caller-owned cache is used later by elimination; batches never overlap.
inline ResidentTeam& cached_execution_team(std::size_t workers);
inline std::uint64_t fused_scan_fpcr() noexcept {
    std::uint64_t value;asm volatile("mrs %0, fpcr":"=r"(value));return value;
}

template<class T> struct FusedPrepScan {
    const T* A;
    const std::size_t n,ld;
    T* scores;
    const std::uint64_t fpcr;
    std::atomic<std::size_t> next{0};
    struct alignas(128) Maximum {UInt<T> value=0;};
    std::array<Maximum,8> maxima{};
    FusedPrepScan(const T* a,std::size_t order,std::size_t stride,T* out)
        :A(a),n(order),ld(stride),scores(out),fpcr(fused_scan_fpcr()) {}
    void execute(std::size_t id) {
        // A mismatched worker leaves all columns available to compatible peers.
        if(fused_scan_fpcr()!=fpcr)return;
        UInt<T> maximum=0;
        for(;;) {
            const auto first=next.fetch_add(16,std::memory_order_relaxed);
            if(first>=n)break;
            const auto count=std::min(std::size_t(16),n-first);
            const auto value=largest_input_scores_columns(A+first*ld,count,n,ld,scores+first);
            maximum=std::max(maximum,value);
        }
        maxima[id].value=maximum;
    }
    static void worker(void* raw,std::size_t id) {
        static_cast<FusedPrepScan*>(raw)->execute(id);
    }
};

template<class T> UInt<T> largest_input_scores(const T* A,std::size_t n,std::size_t ld,T* scores) {
    if(n<512)return largest_input_scores_columns(A,n,n,ld,scores);
    auto& team=cached_execution_team(7);
    FusedPrepScan<T> job(A,n,ld,scores);
    struct BatchGuard {
        ResidentTeam& team;
        bool submitted=false,closed=false;
        void close() noexcept {
            if(closed)return;
            if(submitted)team.wait();
            team.end_batch();closed=true;
        }
        ~BatchGuard() noexcept {close();}
    } guard{team};
    team.begin_batch();
    team.submit(&FusedPrepScan<T>::worker,&job);guard.submitted=true;
    job.execute(7);
    guard.close();
    UInt<T> maximum=0;
    for(const auto& value:job.maxima)maximum=std::max(maximum,value.value);
    return maximum;
}
