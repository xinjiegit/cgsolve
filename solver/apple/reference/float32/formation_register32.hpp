#pragma once
// Ordinary float32 transform rows; four pivots stay resident across victims.
// All sixteen columns must be inside the coefficient matrix's row extent.
__attribute__((noinline)) inline void cg_form_g4_f32(
    float* matrix,std::size_t ld,std::size_t pivot_row,
    std::size_t first,std::size_t last,std::size_t column,
    const float* coefficients){
    if(first>=last)return;
    float* pivot0=matrix+(pivot_row+0)*ld+column;
    float* pivot1=matrix+(pivot_row+1)*ld+column;
    float* pivot2=matrix+(pivot_row+2)*ld+column;
    float* pivot3=matrix+(pivot_row+3)*ld+column;
    float* row=matrix+first*ld+column;
    const float* coeff=coefficients;
    std::size_t count=last-first;
    const std::size_t stride=ld*sizeof(float);
    asm volatile(
        "ldp q0, q1, [%[pivot0], #0]\n"
        "ldp q2, q3, [%[pivot0], #32]\n"
        "ldp q4, q5, [%[pivot1], #0]\n"
        "ldp q6, q7, [%[pivot1], #32]\n"
        "ldp q8, q9, [%[pivot2], #0]\n"
        "ldp q10, q11, [%[pivot2], #32]\n"
        "ldp q12, q13, [%[pivot3], #0]\n"
        "ldp q14, q15, [%[pivot3], #32]\n"
        "1:\n"
        "ldp q16, q17, [%[row], #0]\n"
        "ldp q18, q19, [%[row], #32]\n"
        "ldp q21, q22, [%[coeff]], #32\n"
        "mov v20.16b, v16.16b\n"
        "fmls v20.4s, v0.4s, v21.s[1]\n"
        "fmla v0.4s, v16.4s, v21.s[0]\n"
        "mov v16.16b, v17.16b\n"
        "fmls v16.4s, v1.4s, v21.s[1]\n"
        "fmla v1.4s, v17.4s, v21.s[0]\n"
        "mov v17.16b, v18.16b\n"
        "fmls v17.4s, v2.4s, v21.s[1]\n"
        "fmla v2.4s, v18.4s, v21.s[0]\n"
        "mov v18.16b, v19.16b\n"
        "fmls v18.4s, v3.4s, v21.s[1]\n"
        "fmla v3.4s, v19.4s, v21.s[0]\n"
        "mov v19.16b, v20.16b\n"
        "fmls v19.4s, v4.4s, v21.s[3]\n"
        "fmla v4.4s, v20.4s, v21.s[2]\n"
        "mov v20.16b, v16.16b\n"
        "fmls v20.4s, v5.4s, v21.s[3]\n"
        "fmla v5.4s, v16.4s, v21.s[2]\n"
        "mov v16.16b, v17.16b\n"
        "fmls v16.4s, v6.4s, v21.s[3]\n"
        "fmla v6.4s, v17.4s, v21.s[2]\n"
        "mov v17.16b, v18.16b\n"
        "fmls v17.4s, v7.4s, v21.s[3]\n"
        "fmla v7.4s, v18.4s, v21.s[2]\n"
        "mov v18.16b, v19.16b\n"
        "fmls v18.4s, v8.4s, v22.s[1]\n"
        "fmla v8.4s, v19.4s, v22.s[0]\n"
        "mov v19.16b, v20.16b\n"
        "fmls v19.4s, v9.4s, v22.s[1]\n"
        "fmla v9.4s, v20.4s, v22.s[0]\n"
        "mov v20.16b, v16.16b\n"
        "fmls v20.4s, v10.4s, v22.s[1]\n"
        "fmla v10.4s, v16.4s, v22.s[0]\n"
        "mov v16.16b, v17.16b\n"
        "fmls v16.4s, v11.4s, v22.s[1]\n"
        "fmla v11.4s, v17.4s, v22.s[0]\n"
        "mov v17.16b, v18.16b\n"
        "fmls v17.4s, v12.4s, v22.s[3]\n"
        "fmla v12.4s, v18.4s, v22.s[2]\n"
        "mov v18.16b, v19.16b\n"
        "fmls v18.4s, v13.4s, v22.s[3]\n"
        "fmla v13.4s, v19.4s, v22.s[2]\n"
        "mov v19.16b, v20.16b\n"
        "fmls v19.4s, v14.4s, v22.s[3]\n"
        "fmla v14.4s, v20.4s, v22.s[2]\n"
        "mov v20.16b, v16.16b\n"
        "fmls v20.4s, v15.4s, v22.s[3]\n"
        "fmla v15.4s, v16.4s, v22.s[2]\n"
        "stp q17, q18, [%[row], #0]\n"
        "stp q19, q20, [%[row], #32]\n"
        "add %[row], %[row], %[stride]\n"
        "subs %[count], %[count], #1\n"
        "b.ne 1b\n"
        "stp q0, q1, [%[pivot0], #0]\n"
        "stp q2, q3, [%[pivot0], #32]\n"
        "stp q4, q5, [%[pivot1], #0]\n"
        "stp q6, q7, [%[pivot1], #32]\n"
        "stp q8, q9, [%[pivot2], #0]\n"
        "stp q10, q11, [%[pivot2], #32]\n"
        "stp q12, q13, [%[pivot3], #0]\n"
        "stp q14, q15, [%[pivot3], #32]\n"
        : [row] "+&r"(row), [coeff] "+&r"(coeff), [count] "+&r"(count)
        : [pivot0] "r"(pivot0), [pivot1] "r"(pivot1), [pivot2] "r"(pivot2), [pivot3] "r"(pivot3), [stride] "r"(stride)
        : "cc", "memory", "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10", "v11", "v12", "v13", "v14", "v15", "v16", "v17", "v18", "v19", "v20", "v21", "v22");
}
