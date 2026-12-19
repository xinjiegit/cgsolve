#pragma once
// Source rows/columns in this completed panel are immutable. Identical word
// moves to export_float/export_double, restricted to one 16-column tile.
template<class T> void export_completed_panel(State<T>& s,T* factor,std::size_t ld,
                                               std::size_t first) noexcept {
    constexpr std::size_t C=sizeof(T)==4?4:2;
    const auto end=std::min(s.n,first+16);
    for(auto j=first;j<end;++j)std::fill(factor+j*ld+j+1,factor+j*ld+s.n,T(0));
    for(std::size_t ii=0;ii<end;ii+=64){
        const auto ie=std::min(end,ii+64);
        for(auto j=first;j<end;j+=C)for(auto i=ii;i<ie;i+=C){
            if(i+C<=ie&&j+C<=end&&i+C-1<=j){
                const T*src[C];T*dst[C];
                for(std::size_t c=0;c<C;++c){src[c]=&s.cell(i+c,j);dst[c]=factor+i+(j+c)*ld;}
                transpose_square(src,dst);
            }else for(auto k=j;k<std::min(end,j+C);++k)for(auto r=i;r<std::min(ie,i+C);++r)
                if(r<=k)factor[r+k*ld]=s.cell(r,k);
        }
    }
}
// Validated API extents make each byte count representable. Difference-based
// integer comparison avoids pointer ordering across objects and endpoint wrap.
template<class T> bool async_factor_disjoint(const T* A,std::size_t lda,
                                             const T* factor,std::size_t ldr,
                                             std::size_t n) noexcept {
    const auto a=reinterpret_cast<std::uintptr_t>(A),f=reinterpret_cast<std::uintptr_t>(factor);
    const auto a_bytes=((n-1)*lda+n)*sizeof(T),f_bytes=((n-1)*ldr+n)*sizeof(T);
    return a<=f?f-a>=a_bytes:a-f>=f_bytes;
}
