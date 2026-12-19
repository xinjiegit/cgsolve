#pragma once
// Generated exact ordinary row-FMA graph; dynamic matrix stride.
__attribute__((noinline)) inline void cg_form_g2x8_f64(
    double*matrix,std::size_t ld,std::size_t pivot_row,
    std::size_t first,std::size_t last,std::size_t column,const double*coefficients){
    if(first>=last)return;
    double*pivot0=matrix+(pivot_row+0)*ld+column;
    double*pivot1=matrix+(pivot_row+1)*ld+column;
    double*row=matrix+first*ld+column;
    const double*coeff=coefficients;
    std::size_t count=last-first;
    const std::size_t stride=ld*sizeof(double);
    asm volatile(
        "ldp q0, q1, [%[pivot0], #0]\n"
        "ldp q2, q3, [%[pivot0], #32]\n"
        "ldp q4, q5, [%[pivot1], #0]\n"
        "ldp q6, q7, [%[pivot1], #32]\n"
        "1:\n"
        "ldp q20, q21, [%[row], #0]\n"
        "ldp q22, q23, [%[row], #32]\n"
        "ldp q25, q26, [%[coeff]], #32\n"
        "mov v24.16b, v20.16b\n"
        "fmls v20.2d, v0.2d, v25.d[1]\n"
        "fmla v0.2d, v24.2d, v25.d[0]\n"
        "mov v24.16b, v21.16b\n"
        "fmls v21.2d, v1.2d, v25.d[1]\n"
        "fmla v1.2d, v24.2d, v25.d[0]\n"
        "mov v24.16b, v22.16b\n"
        "fmls v22.2d, v2.2d, v25.d[1]\n"
        "fmla v2.2d, v24.2d, v25.d[0]\n"
        "mov v24.16b, v23.16b\n"
        "fmls v23.2d, v3.2d, v25.d[1]\n"
        "fmla v3.2d, v24.2d, v25.d[0]\n"
        "mov v24.16b, v20.16b\n"
        "fmls v20.2d, v4.2d, v26.d[1]\n"
        "fmla v4.2d, v24.2d, v26.d[0]\n"
        "mov v24.16b, v21.16b\n"
        "fmls v21.2d, v5.2d, v26.d[1]\n"
        "fmla v5.2d, v24.2d, v26.d[0]\n"
        "mov v24.16b, v22.16b\n"
        "fmls v22.2d, v6.2d, v26.d[1]\n"
        "fmla v6.2d, v24.2d, v26.d[0]\n"
        "mov v24.16b, v23.16b\n"
        "fmls v23.2d, v7.2d, v26.d[1]\n"
        "fmla v7.2d, v24.2d, v26.d[0]\n"
        "stp q20, q21, [%[row], #0]\n"
        "stp q22, q23, [%[row], #32]\n"
        "add %[row], %[row], %[stride]\n"
        "subs %[count], %[count], #1\n"
        "b.ne 1b\n"
        "stp q0, q1, [%[pivot0], #0]\n"
        "stp q2, q3, [%[pivot0], #32]\n"
        "stp q4, q5, [%[pivot1], #0]\n"
        "stp q6, q7, [%[pivot1], #32]\n"
        : [row] "+&r"(row), [coeff] "+&r"(coeff), [count] "+&r"(count)
        : [pivot0] "r"(pivot0), [pivot1] "r"(pivot1), [stride] "r"(stride)
        : "cc", "memory", "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v20", "v21", "v22", "v23", "v24", "v25", "v26");
}
__attribute__((noinline)) inline void cg_form_g3x8_f64(
    double*matrix,std::size_t ld,std::size_t pivot_row,
    std::size_t first,std::size_t last,std::size_t column,const double*coefficients){
    if(first>=last)return;
    double*pivot0=matrix+(pivot_row+0)*ld+column;
    double*pivot1=matrix+(pivot_row+1)*ld+column;
    double*pivot2=matrix+(pivot_row+2)*ld+column;
    double*row=matrix+first*ld+column;
    const double*coeff=coefficients;
    std::size_t count=last-first;
    const std::size_t stride=ld*sizeof(double);
    asm volatile(
        "ldp q0, q1, [%[pivot0], #0]\n"
        "ldp q2, q3, [%[pivot0], #32]\n"
        "ldp q4, q5, [%[pivot1], #0]\n"
        "ldp q6, q7, [%[pivot1], #32]\n"
        "ldp q16, q17, [%[pivot2], #0]\n"
        "ldp q18, q19, [%[pivot2], #32]\n"
        "1:\n"
        "ldp q20, q21, [%[row], #0]\n"
        "ldp q22, q23, [%[row], #32]\n"
        "ldp q25, q26, [%[coeff]], #32\n"
        "ldr q27, [%[coeff]], #16\n"
        "mov v24.16b, v20.16b\n"
        "fmls v20.2d, v0.2d, v25.d[1]\n"
        "fmla v0.2d, v24.2d, v25.d[0]\n"
        "mov v24.16b, v21.16b\n"
        "fmls v21.2d, v1.2d, v25.d[1]\n"
        "fmla v1.2d, v24.2d, v25.d[0]\n"
        "mov v24.16b, v22.16b\n"
        "fmls v22.2d, v2.2d, v25.d[1]\n"
        "fmla v2.2d, v24.2d, v25.d[0]\n"
        "mov v24.16b, v23.16b\n"
        "fmls v23.2d, v3.2d, v25.d[1]\n"
        "fmla v3.2d, v24.2d, v25.d[0]\n"
        "mov v24.16b, v20.16b\n"
        "fmls v20.2d, v4.2d, v26.d[1]\n"
        "fmla v4.2d, v24.2d, v26.d[0]\n"
        "mov v24.16b, v21.16b\n"
        "fmls v21.2d, v5.2d, v26.d[1]\n"
        "fmla v5.2d, v24.2d, v26.d[0]\n"
        "mov v24.16b, v22.16b\n"
        "fmls v22.2d, v6.2d, v26.d[1]\n"
        "fmla v6.2d, v24.2d, v26.d[0]\n"
        "mov v24.16b, v23.16b\n"
        "fmls v23.2d, v7.2d, v26.d[1]\n"
        "fmla v7.2d, v24.2d, v26.d[0]\n"
        "mov v24.16b, v20.16b\n"
        "fmls v20.2d, v16.2d, v27.d[1]\n"
        "fmla v16.2d, v24.2d, v27.d[0]\n"
        "mov v24.16b, v21.16b\n"
        "fmls v21.2d, v17.2d, v27.d[1]\n"
        "fmla v17.2d, v24.2d, v27.d[0]\n"
        "mov v24.16b, v22.16b\n"
        "fmls v22.2d, v18.2d, v27.d[1]\n"
        "fmla v18.2d, v24.2d, v27.d[0]\n"
        "mov v24.16b, v23.16b\n"
        "fmls v23.2d, v19.2d, v27.d[1]\n"
        "fmla v19.2d, v24.2d, v27.d[0]\n"
        "stp q20, q21, [%[row], #0]\n"
        "stp q22, q23, [%[row], #32]\n"
        "add %[row], %[row], %[stride]\n"
        "subs %[count], %[count], #1\n"
        "b.ne 1b\n"
        "stp q0, q1, [%[pivot0], #0]\n"
        "stp q2, q3, [%[pivot0], #32]\n"
        "stp q4, q5, [%[pivot1], #0]\n"
        "stp q6, q7, [%[pivot1], #32]\n"
        "stp q16, q17, [%[pivot2], #0]\n"
        "stp q18, q19, [%[pivot2], #32]\n"
        : [row] "+&r"(row), [coeff] "+&r"(coeff), [count] "+&r"(count)
        : [pivot0] "r"(pivot0), [pivot1] "r"(pivot1), [pivot2] "r"(pivot2), [stride] "r"(stride)
        : "cc", "memory", "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23", "v24", "v25", "v26", "v27");
}
