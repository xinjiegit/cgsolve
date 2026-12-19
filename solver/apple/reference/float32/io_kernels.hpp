#pragma once
#include <arm_neon.h>
namespace stable_qr::detail {
template<class T> bool equal_span(const T*data,std::size_t n,T value){
    std::size_t i=0;
    if constexpr(sizeof(T)==4){
        auto target=vdupq_n_f32(value);
        for(;i+4<=n;i+=4)if(vminvq_u32(vceqq_f32(vld1q_f32(data+i),target))!=UINT32_MAX)return false;
    }else{
        auto target=vdupq_n_f64(value);
        for(;i+2<=n;i+=2)if(vminvq_u32(vreinterpretq_u32_u64(vceqq_f64(vld1q_f64(data+i),target)))!=UINT32_MAX)return false;
    }
    for(;i<n;++i)if(data[i]!=value)return false;
    return true;
}
}
