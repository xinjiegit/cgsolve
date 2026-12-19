#pragma once
// Experiment-harness entry points. Not part of the public API in stable_qr.hpp.
namespace stable_qr::harness {
// Algorithm 1 only: general elimination even on structured inputs ("core" arm).
int solve_general_f32(int n, const float* A, int lda, const float* b, float* x, float* factor, int ldr) noexcept;
int solve_general_f64(int n, const double* A, int lda, const double* b, double* x, double* factor, int ldr) noexcept;
// Structured path with compensation disabled ("plain" arm); caller must check is_structured first.
int solve_structured_plain_f32(int n, const float* A, int lda, const float* b, float* x, float* factor, int ldr) noexcept;
int solve_structured_plain_f64(int n, const double* A, int lda, const double* b, double* x, double* factor, int ldr) noexcept;
bool is_structured_f32(int n, const float* A, int lda) noexcept;
bool is_structured_f64(int n, const double* A, int lda) noexcept;
} // namespace stable_qr::harness
