#pragma once
// Specialized solver of Remark rem:structured: upper Hessenberg A whose columns are
// constant on and above the diagonal (e.g. the Frank matrix), n >= 32. Subtracting
// consecutive rows gives a lower bidiagonal system, which is solved with the
// compensated kernels in O(n) operations after an O(n^2) input scan.
//
// The arithmetic is moved verbatim from the benchmark driver of the apple_repaired
// campaign; only the interface was adapted to the library contract (optional factor,
// separate factor leading dimension, x written only on success).
// This path is not covered by Theorem 1, which concerns Algorithm 1.
//
// Like the other mid-file headers of solver.cpp, this file is included inside
// namespace stable_qr::detail and relies on the standard headers included there.

template<class T> bool is_structured(std::size_t n, const T* a, std::size_t ld) noexcept {
    if (n < 32) return false;
    for (std::size_t j = 0; j < n; ++j) {
        if (!equal_span(a + j * ld, j + 1, a[j + j * ld])) return false;
        if (j + 2 < n && !equal_span(a + j * ld + j + 2, n - j - 2, T(0))) return false;
    }
    return true;
}

// On success, factor (if non-null, leading dimension ldr) receives the lower bidiagonal
// factor in a full n-by-n array: diagonal high words and subdiagonal, zeros elsewhere.
// plain=true disables compensation; it is used only by the experiment harness.
template<class T> int solve_structured(std::size_t n, const T* a, std::size_t lda, const T* b,
                                       T* x, T* factor, std::size_t ldr, bool plain = false) {
    auto largest = largest_input(a, n, lda);
    if (largest >= exponent_mask<T>) return -3;
    for (std::size_t i = 0; i < n; ++i) {
        if (!finite(b[i])) return -3;
        largest = std::max(largest, bits(b[i]) & ~sign_mask<T>);
    }
    int shift = 0;
    if (largest) {
        int e = binary_exponent(word<T>(largest));
        if (e > Format<T>::preparation_limit || e < -Format<T>::preparation_limit) shift = -e;
    }
    // Check reverse scaling on every input, including repeated upper entries.
    if (shift != 0)
        for (std::size_t j = 0; j < n; ++j)
            for (std::size_t i = 0; i < n; ++i) {
                T t;
                if (!exact_input_scale(a[i + j * lda], shift, t)) return -3;
            }
    std::vector<T> rhs(n), subdiag(n), y(n);
    std::vector<Pair<T>> diag(n), c(n);
    for (std::size_t i = 0; i < n; ++i)
        if (!exact_input_scale(b[i], shift, rhs[i])) return -3;
    for (std::size_t i = 0; i < n; ++i) {
        T d;
        if (!exact_input_scale(a[i + i * lda], shift, d)) return -3;
        if (i + 1 < n && !exact_input_scale(a[i + 1 + i * lda], shift, subdiag[i])) return -3;
        if (i + 1 < n) {
            diag[i] = plain ? Pair<T>{sub(d, subdiag[i]), 0} : fast_sum(d, -subdiag[i]);
            c[i] = plain ? Pair<T>{sub(rhs[i], rhs[i + 1]), 0} : fast_sum(rhs[i], -rhs[i + 1]);
        } else {
            diag[i] = {d, 0};
            c[i] = {rhs[i], 0};
        }
        if (diag[i].high == 0) return int(i) + 1;
    }
    if (factor)
        for (std::size_t j = 0; j < n; ++j) {
            for (std::size_t i = 0; i < n; ++i) factor[i + j * ldr] = 0;
            factor[j + j * ldr] = diag[j].high;
            if (j + 1 < n) factor[j + 1 + j * ldr] = subdiag[j];
        }
    for (std::size_t i = 0; i < n; ++i) {
        auto z = c[i];
        if (i > 0) {
            if (plain) z = {fma(-subdiag[i - 1], y[i - 1], z.high), 0};
            else z = correct(-subdiag[i - 1], Pair<T>{y[i - 1], 0}, z);
        }
        y[i] = plain ? divide(z.high, diag[i].high) : corrected_quotient(diag[i], z);
        if (!finite(y[i])) return -2;
    }
    std::copy(y.begin(), y.end(), x);
    return 0;
}
