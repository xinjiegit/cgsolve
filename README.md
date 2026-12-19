# Compensated scaled-Givens QR solver

Code, experiment harness, and results for the paper *Compensated Scaled-Givens QR for Linear
Systems: Fast and stable in theory and practice, Lean verification, and rapid AI-assisted
development*.

The solver computes `x = A \ b` for dense `A` by scaled Givens rotations. The rounding errors of the
diagonal and the right-hand side are kept as correction terms through elimination and
back substitution (Algorithm 1 of the paper). Theorem 1 proves that the computed solution
satisfies `||x̂ - x|| / ||x|| ≤ 4nuK / (1 - 4nuK)`, where `K = ||A⁻¹||₂ ||A||_F`, whenever `4nuK < 1`.

This repository holds the Apple M4 Pro implementation, experiments and results, the independent
Linux (AMD EPYC 9354) implementation, experiments and results of appendix `app:linux`, and the Lean
formalization.

## Where each claim of the paper comes from

Paper references are the LaTeX labels of the manuscript.

| Paper | What | Code | Data |
| --- | --- | --- | --- |
| Algorithm 1, `rem:solver-options` | solver (float32 and float64 builds) | [`solver/apple/`](solver/apple/) | — |
| `rem:structured`, `app:frank` | specialized solver for Frank-type matrices | [`solver/apple/float*/structured.hpp`](solver/apple/float32/structured.hpp) | — |
| `sec:theoretical-cost`, `app:cost` | operation counts | paper only | — |
| Theorem `thm:main`, Corollary `cor:first-order`, `app:complete-proof`, `app:lean` | error bounds, formally verified | [`proof/`](proof/) | — |
| `rem:blocked` | grouping the rotations into panels and tasks in their original order leaves the solution unchanged (Lean); the implementation's order returns bit-identical solutions on the 56 test systems | [`proof/OrderedBlocked.lean`](proof/OrderedBlocked.lean), [`experiments/apple/check_bit_identity.py`](experiments/apple/check_bit_identity.py) | — |
| `sec:protocol`, `tab:test-matrices` | test matrices and κ₂ | [`experiments/inputs/`](experiments/inputs/), [`experiments/conditioning/svd/`](experiments/conditioning/svd/) | [`results/conditioning/svd.json`](results/conditioning/svd.json) |
| `tab:premise`, `sec:accuracy` (comparison with the error bound) | rigorous bounds on K | [`experiments/conditioning/`](experiments/conditioning/) | [`results/conditioning/`](results/conditioning/) |
| `sec:accuracy`, `sec:performance`, `tab:accuracy`, `tab:speed`, `tab:lu-time`, `app:experiments` | accuracy and speed on the Apple M4 Pro | [`experiments/apple/`](experiments/apple/) | [`results/apple/`](results/apple/) |
| `rem:solver-options`, `sec:accuracy`, `sec:performance` (Wilkinson's matrix with and without the column order) | column-order study | [`experiments/apple/column_order/`](experiments/apple/column_order/) | [`results/apple/column_order/`](results/apple/column_order/) |
| all paper tables, Figures 2 and 3 | LaTeX tables and figures | [`tables/make_tables.py`](tables/make_tables.py), [`tables/make_intro_figures.py`](tables/make_intro_figures.py) | [`tables/TABLE_MAP.md`](tables/TABLE_MAP.md) |
| `app:linux`, `tab:linux-accuracy-summary`, `tab:linux-timing-summary`, Linux row of `tab:lu-time` | accuracy and speed on the AMD EPYC 9354 (Linux) | [`solver/linux/`](solver/linux/), [`experiments/linux/`](experiments/linux/) | [`results/linux/`](results/linux/) |

## Quick start (Apple silicon, macOS)

Requirements: Apple clang (Xcode Command Line Tools), Python ≥ 3.10, and NumPy 2.2.6 to
regenerate the inputs (`pip install -r requirements.txt`). The tuned QR baselines also need
OpenBLAS and Arm Performance Libraries; see [`experiments/apple/README.md`](experiments/apple/README.md).

```sh
./build.sh                                   # solver, harness, reference, baselines, tests → build/
build/tests/api_test32 && build/tests/api_test64

python3 experiments/inputs/generate.py data/inputs --check experiments/inputs/SHA256SUMS   # ~1.5 GB

# Bit-identity of the solver build with the measured build and with Algorithm 1 (no timing)
python3 experiments/apple/check_bit_identity.py --inputs data/inputs

# Regenerate the paper's Apple tables from the stored results
python3 tables/make_tables.py
```

To use the solver as a library, link `build/float32/libstableqr.a` (or the float64 tree) and include
[`solver/apple/float32/stable_qr.hpp`](solver/apple/float32/stable_qr.hpp):

```cpp
int status = stable_qr::solve_f64(n, A, lda, b, x);   // column-major A; 0 on success
```

See [`solver/apple/README.md`](solver/apple/README.md) for the interface, build options and the
implementation.

## Layout

```
solver/apple/          float32/ and float64/ solver trees (library + headers), reference/ (direct
                       unblocked control), build and implementation notes
experiments/inputs/    generator of the 56 test systems and their SHA-256 sums
experiments/apple/     benchmark harness (driver, default QR/LU, exact residual), plan.json,
                       run_campaign.py, analyze.py, check_bit_identity.py, check_baselines.py,
                       column_order/ (study of the column order of Remark rem:solver-options)
experiments/conditioning/  analytic_bounds.py, certified/ (outward-rounded bounds), svd/ (κ₂)
results/apple/         records, per-system comparisons, summaries, backward errors, environment,
                       column_order/
results/conditioning/  bounds on K, κ₂, and the combined figure data
tables/                make_tables.py, make_intro_figures.py and the map from paper tables and figures
                       to scripts and data
tests/                 API tests of the solver entry points
proof/                 Lean 4 formalization of the error analysis
solver/linux/          Linux sources of the measured builds, their compile options (builds.json), build.py
experiments/linux/     Linux timing drivers, default-baseline driver (lu_study/), protocol, summarize.py
results/linux/         Linux data, report and its renderer, summary of the paper's numbers
```

The raw measurements are not in this repository: the per-call records of the Linux experiments
(`cgsolve-linux-raw.tar.gz`, 531 MB) and the solution vectors of the Apple M4 Pro campaign
(`cgsolve-apple-solutions.tar.gz`, 11 MB) are attached to the [releases](https://github.com/xinjiegit/cgsolve/releases) of this repository.

[`VERIFICATION.md`](VERIFICATION.md) lists every check run on this release and its result.

## Scope of the guarantees

Theorem 1 applies to Algorithm 1, the rounded program, under the arithmetic model of the paper. It does
not cover finite exponent range, compilation, or thread scheduling. The release build is
checked to return bit-identical solutions and factors to a direct, unblocked implementation on
all 56 test systems (`check_bit_identity.py`). That is a finite test, not a proof about the
compiled code. The specialized Frank-type path is not covered by Theorem 1.

## License and citation

MIT License (see [`LICENSE`](LICENSE)). Vendor libraries are not redistributed. If you use this
code, please cite the paper (see [`CITATION.cff`](CITATION.cff)).
