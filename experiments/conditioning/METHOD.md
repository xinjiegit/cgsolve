# Bounds on K and the premise of Theorem 1

Theorem 1 requires `q = 4nuK < 1`, where `K = ||A⁻¹||₂ ||A||_F` and `u = 2⁻²⁴` (float32) or `2⁻⁵³`
(float64). The 28 distinct matrices have identical entries in both precisions, so a single bound
on `K` serves both. The two values of `u` still give different premise outcomes.

| Family | Bound | Script | Result |
| --- | --- | --- | --- |
| Dense dominant, band dominant | upper: symmetric and strictly diagonally dominant, so by Gershgorin `σ_min ≥ min_i (z_ii − Σ_{j≠i} \|z_ij\|)` | [`analytic_bounds.py`](analytic_bounds.py) | premise holds, all 16 |
| Wilkinson | upper: explicit inverse with every row and column of \|A⁻¹\| summing to 1, so `‖A⁻¹‖₂ ≤ 1` | [`analytic_bounds.py`](analytic_bounds.py) | holds for float64; float32 for n ≤ 2400 |
| Grcar | upper: approximate inverse `B` with outward enclosure of `E = AB − I`; if `ρ < 1`, `‖A⁻¹‖₂ ≤ ‖B‖₂ / (1 − ρ)` | [`certified/`](certified/) | holds, all 8 |
| Gaussian, Rademacher; Wilkinson float32 n ≥ 4097 | lower: `‖A⁻¹‖₂ ≥ ‖v‖ / ‖Av‖` for `v` from inverse power iteration, with outward-rounded `‖Av‖` | [`certified/`](certified/) | premise fails for float32 |
| Frank | analytic: `√F² (n−1)! ≤ K ≤ 2n √F² (n−1)!` | [`certified/run_certified.py`](certified/run_certified.py) | premise fails, all 8 |

In total, the premise holds for 30 systems, fails for 18, and remains undetermined for 8 (float64
Gaussian and Rademacher, where the estimated `q` is small but no rigorous upper bound exists).

## Details

**Analytic bounds** ([`analytic_bounds.py`](analytic_bounds.py)) use exact integer and rational
arithmetic on the stored matrices, `A = 2⁻ˢ Z`, and `K` does not depend on `s`. The script checks
symmetry, strict diagonal dominance and the Wilkinson pattern on the stored words. It also checks
the closed-form Wilkinson inverse exactly for n = 2, …, 64.

**Certified numerical bounds** ([`certified/condition_v2.cpp`](certified/condition_v2.cpp)) use
binary64 arithmetic with outward rounding (`nextafter` after every FMA accumulation, outward
square roots and divisions). The program rejects a nonzero FPCR and nonfinite values. For Grcar it
first checks the matrix pattern, then obtains `B` from double LAPACK `GETRF`/`GETRI`, which is not
assumed accurate. It encloses every entry of `E = AB − I`, sets
`ρ = sqrt(‖E‖₁ ‖E‖∞)` and `β = sqrt(‖B‖₁ ‖B‖∞)` rounded upward, and uses the exact value
`‖A‖_F² = 5n − 7`. The lower bounds hold whatever the quality of the iteration vector.
These bounds assume correctly rounded binary64 operations, FMA and square root, round to nearest
without flush to zero, and execution of this source. They are not a formal proof about the
compiled code. [`certified/check_certified.py`](certified/check_certified.py) compares the
program with 70-digit SVDs on nine small matrices. It also checks the Frank inverse formula
exactly for n = 2, …, 9.

**Frank.** With zero-based indices, subtracting each row from the one above gives `DA = L`, where
`D` has unit diagonal and −1 superdiagonal, and `L` is unit lower bidiagonal with `L[i,i−1] = n−i`.
So `(A⁻¹)[i,0] = (−1)ⁱ (n−1)!/(n−1−i)!`, and `‖A⁻¹‖₂ ≥ (n−1)!`. Every entry of `L⁻¹` is at most
`(n−1)!` in magnitude and `‖D‖₂ ≤ 2`, which gives the bracket above, with
`F² = Σ_{j=0}^{n−1} (j+1)(n−j)² + Σ_{k=1}^{n−1} k²`.

**Estimates.** For the other families, two deterministic starts of inverse power iteration on
`A⁻ᵀA⁻¹`, at most 100 iterations each, give the estimates `K_estimate`, which are diagnostic only.
Wilkinson uses its analytic inverse, because LU overflows. These are estimates, not bounds.

**κ₂ (Table `tab:test-matrices`)** ([`svd/`](svd/)): every singular value is computed by
Accelerate `DGESDD` in float64, and the identity `Σσᵢ² = ‖A‖_F²` is checked against the exact
value. For Frank, `κ₂ ≥ √(F²/n) (n−1)!`, printed rounded down.

## Running

```sh
python3 experiments/conditioning/analytic_bounds.py data/inputs/cases.json out.json --check results/conditioning/analytic_bounds.json
CG_OPENBLAS_DYLIB=... python3 experiments/conditioning/certified/run_certified.py --inputs data/inputs --out certified.json
CG_OPENBLAS_DYLIB=... python3 experiments/conditioning/certified/check_certified.py     # needs mpmath
python3 experiments/conditioning/svd/run_svd.py --inputs data/inputs --out svd.json     # needs NumPy
```
