inline void export_float(State<float>&s,float*factor,std::size_t ld){
    for(std::size_t j=0;j<s.n;++j)std::fill(factor+j*ld+j+1,factor+j*ld+s.n,0.f);
    for(std::size_t jj=0;jj<s.n;jj+=16){
        const auto je=std::min(s.n,jj+16);
        for(std::size_t ii=0;ii<je;ii+=64){
            const auto ie=std::min(je,ii+64);
            for(auto j=jj;j<je;j+=4)for(auto i=ii;i<ie;i+=4){
                if(i+4<=ie&&j+4<=je&&i+3<=j){
                    const float*src[4];float*dst[4];
                    for(std::size_t c=0;c<4;++c){src[c]=&s.cell(i+c,j);dst[c]=factor+i+(j+c)*ld;}
                    transpose_square(src,dst);
                }else for(auto k=j;k<std::min(je,j+4);++k)for(auto r=i;r<std::min(ie,i+4);++r)
                    if(r<=k)factor[r+k*ld]=s.cell(r,k);
            }
        }
    }
}

inline void export_double(State<double>&s,double*factor,std::size_t ld){
    for(std::size_t j=0;j<s.n;++j)std::fill(factor+j*ld+j+1,factor+j*ld+s.n,0.0);
    for(std::size_t jj=0;jj<s.n;jj+=16){
        const auto je=std::min(s.n,jj+16);
        for(std::size_t ii=0;ii<je;ii+=64){
            const auto ie=std::min(je,ii+64);
            for(auto j=jj;j<je;j+=2)for(auto i=ii;i<ie;i+=2){
                if(i+2<=ie&&j+2<=je&&i+1<=j){
                    const double*src[2];double*dst[2];
                    for(std::size_t c=0;c<2;++c){src[c]=&s.cell(i+c,j);dst[c]=factor+i+(j+c)*ld;}
                    transpose_square(src,dst);
                }else for(auto k=j;k<std::min(je,j+2);++k)for(auto r=i;r<std::min(ie,i+2);++r)
                    if(r<=k)factor[r+k*ld]=s.cell(r,k);
            }
        }
    }
}
