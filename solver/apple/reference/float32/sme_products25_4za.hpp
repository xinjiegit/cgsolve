#pragma once
#include <arm_sme.h>
#include <arm_sve.h>
#include <cstddef>

// Pointer/integer ordinary interfaces only. The compiler owns SM/ZA transitions.
namespace cg_sme_products25 {
inline bool available() noexcept {return __arm_has_sme();}

__arm_locally_streaming __attribute__((target("sme"),noinline))
inline std::size_t streaming_bytes() noexcept {return svcntsb();}

// Four disjoint ZA32 tiles cover one32x32 output block.
// packed = E then H, each64x64, K-major within contiguous16-row groups.
// Both products share one private-ZA streaming region. No external calls here.
__arm_locally_streaming __arm_new("za")
__attribute__((target("sme"),noinline))
inline bool run(const float*packed,const float*pivot,float*output,float*victim,
                std::size_t victim_stride,std::size_t columns) noexcept {
    if(columns==0||columns%32||columns>128||victim_stride!=128)return false;
    if(svcntsb()!=64)return false;
    const auto pg=svptrue_b32();
    for(std::size_t product=0;product<2;++product){
        const auto*coeff=packed+product*4096;
        const auto*input=product?pivot:victim;
        const auto input_stride=product?columns:victim_stride;
        const auto*initial=product?victim:pivot;
        const auto initial_stride=product?victim_stride:columns;
        auto*result=product?victim:output;
        const auto result_stride=product?victim_stride:columns;
        for(std::size_t row=0;row<64;row+=32){
            for(std::size_t col=0;col<columns;col+=32){
                for(unsigned r=0;r<16;++r){
                    svld1_hor_za32(0,r,pg,initial+(row+r)*initial_stride+col);
                    svld1_hor_za32(1,r,pg,initial+(row+r)*initial_stride+col+16);
                    svld1_hor_za32(2,r,pg,initial+(row+16+r)*initial_stride+col);
                    svld1_hor_za32(3,r,pg,initial+(row+16+r)*initial_stride+col+16);
                }
                for(std::size_t k=0;k<64;++k){
                    const auto a0=svld1_f32(pg,coeff+row*64+k*16);
                    const auto a1=svld1_f32(pg,coeff+(row+16)*64+k*16);
                    const auto b0=svld1_f32(pg,input+k*input_stride+col);
                    const auto b1=svld1_f32(pg,input+k*input_stride+col+16);
                    svmopa_za32_f32_m(0,pg,pg,a0,b0);
                    svmopa_za32_f32_m(1,pg,pg,a0,b1);
                    svmopa_za32_f32_m(2,pg,pg,a1,b0);
                    svmopa_za32_f32_m(3,pg,pg,a1,b1);
                }
                for(unsigned r=0;r<16;++r){
                    svst1_hor_za32(0,r,pg,result+(row+r)*result_stride+col);
                    svst1_hor_za32(1,r,pg,result+(row+r)*result_stride+col+16);
                    svst1_hor_za32(2,r,pg,result+(row+16+r)*result_stride+col);
                    svst1_hor_za32(3,r,pg,result+(row+16+r)*result_stride+col+16);
                }
            }
        }
    }
    return true;
}
} // namespace cg_sme_products25
