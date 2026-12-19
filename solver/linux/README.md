# Linux solver (AMD EPYC 9354)

An independent implementation of Algorithm 1 for x86-64 Linux, reconstructed from the Apple
implementation and tuned for a dual-socket AMD EPYC 9354 (appendix `app:linux`). It returns the same
solutions as the Apple solver: on all 48 non-Frank test systems the returned vectors are
bit-identical to the Apple ones.

One build was selected per precision and size. Each build is a single self-contained
source file with compile-time options (`-DCG_*`) that set the schedule, packing and thread layout.

## Builds used for the paper

**QR-timing study** (Table `tab:linux-timing-summary`; [`src/`](src/)):

| Precision | n | Source | Threads | Recipe |
| --- | --- | --- | ---: | --- |
| float32 | 1025 | [`linux-hoisted-cas-N1.cpp`](src/linux-hoisted-cas-N1.cpp) | 4 | `hoisted_cas_N1_32_gcc11_reserved2` |
| float32 | 2400 | [`linux-hoisted-cas-N1-panel64.cpp`](src/linux-hoisted-cas-N1-panel64.cpp) | 16 | `combo_panel64_N1_32_k8` |
| float32 | 4097, 5777 | [`linux-hoisted-cas-N1-panel64.cpp`](src/linux-hoisted-cas-N1-panel64.cpp) | 32 | `combo_panel64_N1_32_k8` |
| float64 | 1025 | [`E_adaptive_general.cpp`](src/E_adaptive_general.cpp) | 4 | `E_adaptive64_general` |
| float64 | 2400 | [`N1-unpacked-hoisted64.cpp`](src/N1-unpacked-hoisted64.cpp) | 16 | `N1_unpacked_aos_hoisted64_on01` |
| float64 | 4097, 5777 | [`linux-hcas-E-panel64-strips.cpp`](src/linux-hcas-E-panel64-strips.cpp) | 32 | `final_strip_merge_E_64_rows64` |

**Default-baseline study** (Linux row of Table `tab:lu-time`): our solver was timed against AOCL LU
with the builds below. Only float64 LU times are reported
in the paper (see `app:linux-lu`).

| Precision | n | Source | Threads | Recipe |
| --- | --- | --- | ---: | --- |
| float32 | 1025 | [`lu_study/N1_adaptive_general.cpp`](lu_study/N1_adaptive_general.cpp) | 4 | `N1_adaptive32_lazy_LTO_general` |
| float32 | 2400; 4097, 5777 | [`lu_study/N1_adaptive_general.cpp`](lu_study/N1_adaptive_general.cpp) | 16; 32 | `N1_adaptive32_lazy_LTO_general_reserved8` |
| float64 | 1025 | [`src/E_adaptive_general.cpp`](src/E_adaptive_general.cpp) | 4 | `E_adaptive64_general` |
| float64 | 2400 | [`lu_study/N1_unpacked_general.cpp`](lu_study/N1_unpacked_general.cpp) | 16 | `N1_unpacked_lazy_general` |
| float64 | 4097, 5777 | [`src/E_adaptive_general.cpp`](src/E_adaptive_general.cpp) | 32 | `E_adaptive64_general_reserved8` |

All runs use panel 16 and flags 0. [`builds.json`](builds.json) gives, for every build, the exact
compiler options and the SHA-256 of the source. The SHA-256 of the measured libraries are recorded
with their configurations in `results/linux/data/qr/HISTORICAL_CANONICAL.json`.

## Building

```sh
python3 solver/linux/build.py --dry-run   # print the recorded commands
python3 solver/linux/build.py             # build into build/linux/
```

Every build uses `g++-11 -std=c++20 -O3 -march=native -ffp-contract=off -fno-fast-math -fopenmp-simd
-pthread -fPIC -shared` plus its `-DCG_*` options; some add `-flto=1`. FMAs are written explicitly, and
contraction and fast-math must stay disabled. The measured libraries were built with GCC 11.4.0 on
Ubuntu 22.04.5; because of `-march=native`, a rebuild on another host can differ in code generation.
`build.py` also builds the three drivers of [`../../experiments/linux/`](../../experiments/linux/).

## Interface

Each library exports a C interface, loaded by the drivers with `dlopen`:

```c
void* hh_workspace_create(int n, int bits, int panel, int threads);
void  gqr_configure(void* ws, int threads, int flags);
int   hh_solve_only_f32(int n, int lda, const float*  A, const float*  b, float*  x, void* ws);
int   hh_solve_only_f64(int n, int lda, const double* A, const double* b, double* x, void* ws);
void  qrh_workspace_destroy(void* ws);
```

`A` is column-major; the return value is 0 on success. Threads are pinned by the caller (see
`experiments/linux/`). The libraries implement the general algorithm only; the specialized Frank
solver used by the default-baseline study is in [`../../experiments/linux/lu_study/structural.hpp`](../../experiments/linux/lu_study/structural.hpp).
