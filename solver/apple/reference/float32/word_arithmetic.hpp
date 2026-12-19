#ifndef STABLE_QR_WORD_ARITHMETIC_HPP
#define STABLE_QR_WORD_ARITHMETIC_HPP

// Working-word arithmetic of the paper's model: round to nearest, explicit FMA, no contraction.
#include <bit>
#include <cfloat>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <type_traits>

#if defined(__FAST_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__)
#error "The solver arithmetic must not be compiled with fast/finite-only math"
#endif
#if FLT_EVAL_METHOD != 0
#error "Working-type evaluation is required; excess-precision evaluation is unsupported"
#endif

#if defined(__clang__)
#pragma STDC FENV_ACCESS OFF
#pragma clang fp contract(off)
#pragma clang fp reassociate(off)
#endif

namespace stable_qr::detail {

template<class T> struct Format;
template<> struct Format<float> {
    using UInt = std::uint32_t;
    static constexpr int fraction_bits = 23;
    static constexpr int exponent_bits = 8;
    static constexpr int bias = 127;
    static constexpr int preparation_limit = 16;
    static constexpr int weight_limit = 62;
    static constexpr std::size_t solve_group = 4;
};
template<> struct Format<double> {
    using UInt = std::uint64_t;
    static constexpr int fraction_bits = 52;
    static constexpr int exponent_bits = 11;
    static constexpr int bias = 1023;
    static constexpr int preparation_limit = 128;
    static constexpr int weight_limit = 510;
    static constexpr std::size_t solve_group = 2;
};

static_assert(sizeof(float) == sizeof(std::uint32_t));
static_assert(sizeof(double) == sizeof(std::uint64_t));
static_assert(std::numeric_limits<float>::is_iec559 &&
              std::numeric_limits<float>::radix == 2 &&
              std::numeric_limits<float>::digits == 24 &&
              std::numeric_limits<float>::min_exponent == -125 &&
              std::numeric_limits<float>::max_exponent == 128);
static_assert(std::numeric_limits<double>::is_iec559 &&
              std::numeric_limits<double>::radix == 2 &&
              std::numeric_limits<double>::digits == 53 &&
              std::numeric_limits<double>::min_exponent == -1021 &&
              std::numeric_limits<double>::max_exponent == 1024);

template<class T> using UInt = typename Format<T>::UInt;
template<class T> constexpr UInt<T> hidden_bit = UInt<T>{1} << Format<T>::fraction_bits;
template<class T> constexpr UInt<T> fraction_mask = hidden_bit<T> - UInt<T>{1};
template<class T> constexpr UInt<T> exponent_max =
    (UInt<T>{1} << Format<T>::exponent_bits) - UInt<T>{1};
template<class T> constexpr UInt<T> exponent_mask =
    exponent_max<T> << Format<T>::fraction_bits;
template<class T> constexpr UInt<T> sign_mask =
    UInt<T>{1} << (Format<T>::fraction_bits + Format<T>::exponent_bits);

template<class T> UInt<T> bits(T x) noexcept { return std::bit_cast<UInt<T>>(x); }
template<class T> T word(UInt<T> x) noexcept { return std::bit_cast<T>(x); }
template<class T> T magnitude(T x) noexcept { return word<T>(bits(x) & ~sign_mask<T>); }
template<class T> bool finite(T x) noexcept {
    return (bits(x) & exponent_mask<T>) != exponent_mask<T>;
}
template<class T> bool nan(T x) noexcept {
    return (bits(x) & exponent_mask<T>) == exponent_mask<T> &&
           (bits(x) & fraction_mask<T>) != 0;
}

// Each function denotes exactly one RN node, with a typed storage boundary.
// Do not combine, reassociate, or replace division with reciprocal multiplication.
// Volatile also keeps written correction nodes visible even when their returned
// low word is discarded. It does not replace the required compiler flags.
template<class T> T add(T a, T b) noexcept {
    T r = a + b;
    return r;
}
template<class T> T sub(T a, T b) noexcept {
    T r = a - b;
    return r;
}
template<class T> T mul(T a, T b) noexcept {
    T r = a * b;
    return r;
}
template<class T> T divide(T a, T b) noexcept {
    T r = a / b;
    return r;
}
template<class T> T fma(T a, T b, T c) noexcept {
    static_assert(std::is_same_v<decltype(std::fma(a, b, c)), T>);
    T r = std::fma(a, b, c);
    return r;
}

// Pages 9, 45: correctly rounded IEEE power-of-two encoding, using integers.
// No FP scaling operation, intermediate scale factor, or repeated small shift.
// Zero signs survive. Nonfinite encodings are copied (local exceptional choice).
template<class T> T encode_power_of_two(T x, int shift) noexcept {
    using F = Format<T>;
    using U = UInt<T>;
    const U raw = bits(x);
    const U sign = raw & sign_mask<T>;
    const U mag = raw & ~sign_mask<T>;
    const U exp = (mag & exponent_mask<T>) >> F::fraction_bits;
    if (shift == 0 || mag == 0 || exp == exponent_max<T>) return x;

    U significand = mag & fraction_mask<T>;
    int exponent;
    if (exp != 0) {
        significand |= hidden_bit<T>;
        exponent = static_cast<int>(exp) - F::bias;
    } else {
        // Normalize an existing subnormal exactly using integer shifts.
        const int left = F::fraction_bits + 1 - static_cast<int>(std::bit_width(significand));
        significand <<= left;
        exponent = 1 - F::bias - left;
    }
    const long long target = static_cast<long long>(exponent) + shift;
    constexpr int minimum = 1 - F::bias;
    constexpr int maximum = F::bias;
    if (target > maximum) return word<T>(sign | exponent_mask<T>);
    if (target >= minimum) {
        const U new_exp = static_cast<U>(target + F::bias);
        return word<T>(sign | (new_exp << F::fraction_bits) |
                       (significand & fraction_mask<T>));
    }

    // One nearest-even right shift into the subnormal lattice. A rounded
    // significand equal to hidden_bit directly encodes the smallest normal.
    const long long right = static_cast<long long>(minimum) - target;
    if (right > F::fraction_bits + 1) return word<T>(sign);
    const int count = static_cast<int>(right); // 1..24 or 1..53; never word width
    U rounded = significand >> count;
    const U remainder = significand & ((U{1} << count) - U{1});
    const U halfway = U{1} << (count - 1);
    if (remainder > halfway || (remainder == halfway && (rounded & U{1}) != 0)) {
        ++rounded;
    }
    return word<T>(sign | rounded);
}

// ilogb of a finite nonzero word, computed without floating arithmetic.
template<class T> int binary_exponent(T x) noexcept {
    using F = Format<T>;
    const UInt<T> mag = bits(x) & ~sign_mask<T>;
    const UInt<T> exp = (mag & exponent_mask<T>) >> F::fraction_bits;
    if (exp != 0) return static_cast<int>(exp) - F::bias;
    return 1 - F::bias - F::fraction_bits +
           static_cast<int>(std::bit_width(mag)) - 1;
}

// Listing 2: numerical reverse equality, not byte equality. The encoder itself
// preserves signed zeros. No analogous reverse check is added to maintenance.
template<class T> bool exact_input_scale(T x, int shift, T& y) noexcept {
    y = encode_power_of_two(x, shift);
    return finite(y) && encode_power_of_two(y, -shift) == x;
}

} // namespace stable_qr::detail
#endif
