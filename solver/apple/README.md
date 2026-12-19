# Apple M4 Pro solver

Two source trees implement Algorithm 1 of the paper. Each is tuned for one precision:

| Tree | Used for | Differences |
| --- | --- | --- |
| [`float32/`](float32/) | float32 problems | replay tasks of at most 4 rotation banks; float32-specific kernels |
| [`float64/`](float64/) | float64 problems | replay tasks of at most 8 banks; fused cross-bank kernel for 2–4 banks |

Both trees perform the same rounded operations, those of Algorithm 1, in a different schedule, and
each tree builds both precisions. [`reference/`](reference/) holds the direct, unblocked control
used to check this (see below).

## Interface

[`float32/stable_qr.hpp`](float32/stable_qr.hpp) (identical in both trees) declares

```cpp
int stable_qr::solve_f32(int n, const float*  A, int lda, const float*  b, float*  x,
                         float*  factor_high = nullptr, int ld_factor = 0) noexcept;
int stable_qr::solve_f64(int n, const double* A, int lda, const double* b, double* x,
                         double* factor_high = nullptr, int ld_factor = 0) noexcept;
```

`A` is column-major. The return value is 0 on success. The header documents the error codes, the
aliasing rules and the floating-point prerequisites: round to nearest, gradual underflow, no
traps. The optional `factor_high` receives the high words of the triangular factor.

When `A` is upper Hessenberg with every column constant on and above the diagonal, such as the
Frank matrix, and `n ≥ 32`, the solver uses the specialized method of Remark `rem:structured`
([`structured.hpp`](float32/structured.hpp)). It subtracts consecutive rows and solves the
resulting lower bidiagonal system with the same compensated kernels. In that case
`factor_high` receives the lower bidiagonal factor. This path is not covered by Theorem 1.

## Building

[`../../build.sh`](../../build.sh) uses the flags recorded for the measured build:

```
clang++ -std=c++20 -O3 -mcpu=apple-m4 -fno-fast-math -ffp-contract=off -Wno-deprecated-declarations
        (-funroll-loops -DCG_FLOAT32_ONLY | -DCG_FLOAT64_ONLY) -c solver.cpp
```

FMAs are written explicitly. Contraction and fast-math must stay disabled, because they would
change the rounded program. `./build.sh ubsan` builds everything with
UndefinedBehaviorSanitizer. The measured campaign used Apple clang 21.0.0 on macOS 26.5.

Elimination teams, counting the calling thread, are configured in the sources:

| n | 1025 | 2400 | 4097 | 5777 |
| --- | ---: | ---: | ---: | ---: |
| float32 | 8 | 8 | 12 | 12 |
| float64 | 8 | 12 | 12 | 12 |

## How the implementation is organized

- **Column tiles.** The matrix is stored in physical tiles of at most 16 columns. Each replay task
  owns one tile, so threads update disjoint entries without synchronization inside a task.
- **Recorded rotation banks.** The rotation coefficients are generated in the original panel order
  and stored in immutable banks of 16 pivots, together with the exact power-of-two row rescaling
  shifts. A tile replays a consecutive run of banks. This gives cache reuse similar to blocking
  without forming transformation matrices.
- **Literal FMA replay.** Each rotation is applied as its recorded FMA pair to the old top and
  bottom entries. SIMD lanes run over independent entries, never along a dependent chain, so
  nothing is reassociated.
- **Panel sealing.** The next coefficient panel is generated only after its tile has consumed all
  preceding banks. Rotations on disjoint row pairs commute exactly, so reordering them leaves
  the state unchanged.
- **Compensated parts.** The diagonal, the right-hand side (which replays the same banks with its
  own progress counter), and back substitution use the scalar compensated kernels of the paper
  (`kernels.hpp`, `word_arithmetic.hpp`).

The tree contains only the files the compiler includes for the library and the benchmark driver.
A few included headers, the `sme_*` files, come from earlier development stages and are
not called on the elimination path used in the paper's runs.

## Checks

- [`../../tests/api_test.cpp`](../../tests/api_test.cpp) tests the entry points: structured
  dispatch, optional factor, `ld_factor ≠ lda`, `n < 32` fallback, and `x` left untouched on failure.
- [`../../experiments/apple/check_bit_identity.py`](../../experiments/apple/check_bit_identity.py)
  checks two things on all 56 test systems. First, the release build reproduces the solution and
  factor words of the measured build. Second, its general path (`core` arm) reproduces the words of
  the direct reference in [`reference/`](reference/), which is the same tree calling the
  unblocked elimination. These are finite tests, not a proof about the compiled code.

## Provenance

The measured binaries were built from these sources with the specialized Frank solver located
in the benchmark driver instead of the library. In this release it was moved, unchanged in
arithmetic, into `structured.hpp` and behind `solve_f32/f64`. The checks above confirm
identical output words on all 56 systems.
