#ifndef STABLE_QR_KERNELS_HPP
#define STABLE_QR_KERNELS_HPP

#include "word_arithmetic.hpp"

namespace stable_qr::detail {

template<class T> struct Pair { T high; T low; };

// Listing 1, p. 7. Ties select the first input, and the high sum is evaluated
// in the original argument order before choosing the larger operand.
template<class T> Pair<T> fast_sum(T a, T b) noexcept {
    const T s = add(a, b);
    const bool first = magnitude(a) >= magnitude(b);
    const T big = first ? a : b;
    const T small = first ? b : a;
    const T difference = sub(s, big);
    const T tail = sub(small, difference);
    return {s, tail};
}

template<class T> Pair<T> product(T alpha, T w) noexcept {
    const T p = mul(alpha, w);
    const T error = fma(alpha, w, -p);
    return {p, error};
}

template<class T> Pair<T> deferred_correct(T alpha, Pair<T> w, Pair<T> v) noexcept {
    const Pair<T> p = product(alpha, w.high);
    const Pair<T> s = fast_sum(v.high, p.high);
    const T tail = fma(alpha, w.low, v.low);
    const T errors = add(p.low, s.low);
    const T correction = add(errors, tail);
    return {s.high, correction};
}

template<class T> Pair<T> correct(T alpha, Pair<T> w, Pair<T> v) noexcept {
    const Pair<T> loose = deferred_correct(alpha, w, v);
    return fast_sum(loose.high, loose.low);
}

template<class T> Pair<T> add_product(T alpha, T a, Pair<T> v) noexcept {
    const Pair<T> p = product(alpha, a);
    const Pair<T> s = fast_sum(v.high, p.high);
    const T errors = add(p.low, s.low);
    const T correction = add(errors, v.low); // no low-tail FMA here
    return fast_sum(s.high, correction);
}

// Denominator FIRST, matching CQ(a,z) in the manuscript, Eq. (8), p. 16.
template<class T> T corrected_quotient(Pair<T> a, Pair<T> z) noexcept {
    const T q0 = divide(z.high, a.high);
    const T residual = fma(-q0, a.high, z.high);
    const T tail = fma(-q0, a.low, z.low);
    const T sum = add(residual, tail);
    const T dq = divide(sum, a.high);
    return add(q0, dq);
}

template<class T> struct Maintenance { T weight; int row_shift; };

// Listing 4, pp. 10-11. A nonfinite weight does not enter maintenance.
template<class T> Maintenance<T> maintain_weight(T weight) noexcept {
    constexpr int B = Format<T>::weight_limit;
    const T first = encode_power_of_two(T{1}, B);
    const T second = encode_power_of_two(T{1}, 2 * B);
    if (weight > first && finite(weight)) {
        const int m = weight <= second ? B : 2 * B;
        return {encode_power_of_two(weight, -m), -m / 2};
    }
    return {weight, 0};
}

enum class Form : unsigned char { identity = 0, ordinary = 1, exchanged = 2 };
template<class T> struct Gate {
    Form form;
    T alpha;
    T beta;
    int top_shift;
    int bottom_shift;
    T top_weight;
    T bottom_weight;
    Pair<T> pivot;
};

template<class T> Gate<T> generate(T a, T ell, T z, T f, T g) noexcept {
    if (z == T{0}) return {Form::identity, T{0}, T{0}, 0, 0, f, g, {a, ell}};
    Gate<T> r{};
    T fnew;
    T gnew;
    if (a != T{0} && magnitude(a) >= magnitude(z)) {
        r.form = Form::ordinary;
        r.beta = corrected_quotient(Pair<T>{a, ell}, Pair<T>{z, T{0}});
        const T rho = divide(f, g);
        r.alpha = mul(rho, r.beta);
        const T h = fma(r.alpha, r.beta, T{1});
        fnew = mul(f, h);
        gnew = mul(g, h);
        r.pivot = correct(r.alpha, Pair<T>{z, T{0}}, Pair<T>{a, ell});
    } else {
        r.form = Form::exchanged;
        r.beta = corrected_quotient(Pair<T>{z, T{0}}, Pair<T>{a, ell});
        const T rho = divide(g, f);
        r.alpha = mul(rho, r.beta);
        const T h = fma(r.alpha, r.beta, T{1});
        fnew = mul(g, h); // old g, old f; output-row order
        gnew = mul(f, h);
        r.pivot = correct(r.alpha, Pair<T>{a, ell}, Pair<T>{z, T{0}});
    }
    const Maintenance<T> top = maintain_weight(fnew);
    const Maintenance<T> bottom = maintain_weight(gnew);
    r.top_weight = top.weight;
    r.bottom_weight = bottom.weight;
    r.top_shift = top.row_shift;
    r.bottom_shift = bottom.row_shift;
    return r; // pivot is still unscaled; caller applies the recorded row shift
}

template<class T> struct DiagonalOutputs { T top; Pair<T> bottom; };

// Listing 5, pp. 11-12. Only the upper low is discarded. Both calls see old
// operands; the exchanged bottom addend has a literal positive-zero low.
template<class T, class R> DiagonalOutputs<T> diagonal_update(const R& r,
                                                    T v, T wh, T wl) noexcept {
    Pair<T> top;
    Pair<T> bottom;
    if (r.form == Form::ordinary) {
        top = correct(r.alpha, Pair<T>{wh, wl}, Pair<T>{v, T{0}});
        bottom = correct(-r.beta, Pair<T>{v, T{0}}, Pair<T>{wh, wl});
    } else {
        top = correct(r.alpha, Pair<T>{v, T{0}}, Pair<T>{wh, wl});
        bottom = correct(r.beta, Pair<T>{wh, wl}, Pair<T>{-v, T{0}});
    }
    return {top.high, bottom};
}

} // namespace stable_qr::detail
#endif
