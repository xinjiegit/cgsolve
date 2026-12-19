#ifndef STABLE_QR_RECONSTRUCTION_HPP
#define STABLE_QR_RECONSTRUCTION_HPP

// Compensated scaled-Givens solver (Algorithm 1 of the paper).
namespace stable_qr {

// Solve A*x=b in the input precision. A is column-major: A[i+j*lda].
// n >= 1, lda >= n; b and x have n entries. All pointers except factor_high
// must be nonnull. Optional factor_high has leading dimension ld_factor >= n;
// when absent, ld_factor must be zero. Only active factor entries are written.
// The factor is the transformed upper HIGH matrix, not the retained full factor.
// Diagonal lows remain private and ARE used by the terminal solve.
//
// Usual in-place aliases A=factor_high and b=x are supported. Other overlap,
// particularly factor_high/x overlap, is outside the contract. The caller owns
// storage and must provide enough accessible words for the stated dimensions.
//
// Return: 0 success; -1 invalid arguments/size; -2 nonfinite solution;
// -3 nonfinite input or non-reversible preparation scaling;
// j+1 > 0 nonfinite generated pivot or final zero diagonal at zero-based j;
// -4 allocation failure; -5 rounding mode is not FE_TONEAREST.
// Positive status is not a mathematical singularity certificate.
// Only success promises valid output. x is written only on success; factor_high
// may already have been written if substitution subsequently fails.
//
// For upper Hessenberg A whose columns are constant on and above the diagonal
// (n >= 32), the solver uses the specialized method of Remark rem:structured
// instead of elimination. In that case factor_high, if given, receives the lower
// bidiagonal factor (diagonal and subdiagonal) in a full n-by-n array with zeros
// elsewhere.
//
// Requires gradual underflow, disabled FP traps, and the documented strict
// compilation policy. Success does not certify the paper's EFT/range premises.
int solve_f32(int n, const float* A, int lda, const float* b, float* x,
              float* factor_high = nullptr, int ld_factor = 0) noexcept;
int solve_f64(int n, const double* A, int lda, const double* b, double* x,
              double* factor_high = nullptr, int ld_factor = 0) noexcept;

} // namespace stable_qr

#endif
