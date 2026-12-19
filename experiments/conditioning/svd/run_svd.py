#!/usr/bin/env python3
"""2-norm condition numbers kappa_2(A) of the test matrices (Table tab:test-matrices).

Full SVD (Accelerate DGESDD, JOBZ=N, float64) of the 24 distinct non-Frank matrices; the
float32 and float64 systems share the same entries. Each SVD is checked by the identity
sum sigma_i^2 = ||A||_F^2 (exact). For Frank, kappa_2 is bounded below analytically,
sqrt(F2/n) (n-1)!, printed downward to three significant digits.
Usage: python3 run_svd.py --inputs <dir with cases.json> --out <file.json> [--build build]   (NumPy required)
"""
import argparse, json, math, os, subprocess
from decimal import Decimal, localcontext, ROUND_FLOOR
from fractions import Fraction
from pathlib import Path
import numpy as np

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--inputs', required=True); ap.add_argument('--out', required=True)
    ap.add_argument('--build', default='build'); args = ap.parse_args()
    exe = Path(args.build) / 'conditioning' / 'svd'; inputs = Path(args.inputs)
    env = {k: v for k, v in os.environ.items() if k not in ('VECLIB_MAXIMUM_THREADS', 'OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'OPENBLAS_LIBRARY')}
    results = []
    for c in json.loads((inputs / 'cases.json').read_text()):
        if c['bits'] != 64:
            continue
        n, family = c['n'], c['family']
        a = np.fromfile(inputs / c['raw'], dtype='<f8', count=n * n)
        scaled = np.ldexp(a, c['shift']); assert np.all(scaled == np.trunc(scaled))
        im = scaled.astype(np.int64); m = int(np.max(abs(im))); assert n * n * m * m < 2 ** 63
        F2 = Fraction(int(np.sum(im * im, dtype=np.int64)), 2 ** (2 * c['shift'])); del a, scaled, im
        row = dict(family=family, n=n, exact_A_frobenius_squared_norm=str(F2))
        if family == 'Frank':
            fact = math.factorial(n - 1); square = F2 * fact * fact / n
            with localcontext() as ctx:
                ctx.prec = 80
                lower = (Decimal(square.numerator) / Decimal(square.denominator)).sqrt(); e = lower.adjusted()
                mant = int((lower / Decimal(10) ** (e - 2)).to_integral_value(rounding=ROUND_FLOOR))
            display = mant * 10 ** (e - 2); assert Fraction(display * display) <= square < Fraction((display + 10 ** (e - 2)) ** 2)
            row.update(kappa2=f'{mant / 100:.2f}e+{e}', method='analytic lower bound sqrt(F2/n)*(n-1)!', is_lower_bound=True)
        else:
            z = json.loads(subprocess.run([str(exe), str(inputs / c['raw']), str(n)], env=dict(env, LAPACK_BACKEND='modern'),
                                          capture_output=True, text=True, check=True).stdout)
            assert z['valid'] and z['info'] == 0 and len(z['singular_values']) == n
            ss = z['singular_values']; identity_error = abs(math.fsum(x * x for x in ss) / float(F2) - 1); assert identity_error < 1e-12
            row.update(sigma_max=ss[0], sigma_min=ss[-1], kappa2=ss[0] / ss[-1], K_from_svd=math.sqrt(float(F2)) / ss[-1],
                       svd_frobenius_identity_relative_error=identity_error, is_lower_bound=False,
                       method='Apple Accelerate DGESDD, float64, JOBZ=N, all singular values')
        results.append(row); print(family, n, row['kappa2'], flush=True)
    Path(args.out).write_text(json.dumps(results, indent=2) + '\n')

if __name__ == '__main__':
    main()
