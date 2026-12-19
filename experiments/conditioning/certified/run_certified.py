#!/usr/bin/env python3
"""Numerically certified bounds on K = ||A^{-1}||_2 ||A||_F (see ../METHOD.md).

For the 28 distinct matrices (float64 copies; float32 entries are identical), condition_v2
computes, with outward-rounded scalar arithmetic:
  K_lower    for every family except Frank, from ||A^{-1}||_2 >= ||v|| / ||Av|| (v from inverse
             power iteration); proves the premise 4nuK < 1 fails when 4nu K_lower >= 1;
  K_upper    for Grcar, from an approximate inverse B with ||AB - I|| < 1;
  K_estimates  inverse power iteration estimates (not bounds).
Frank uses the analytic bracket sqrt(F2)(n-1)! <= K <= 2n sqrt(F2)(n-1)!.

Usage: CG_OPENBLAS_DYLIB=... python3 run_certified.py --inputs <dir with cases.json> --out <file.json> [--build build]
"""
import argparse, json, math, os, subprocess, sys
from fractions import Fraction
from pathlib import Path

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--inputs', required=True); ap.add_argument('--out', required=True)
    ap.add_argument('--build', default='build')
    args = ap.parse_args()
    exe = Path(args.build) / 'conditioning' / 'condition_v2'
    lib = os.environ.get('CG_OPENBLAS_DYLIB') or sys.exit('set CG_OPENBLAS_DYLIB (OpenBLAS is used for the LU of the approximate inverse)')
    env = dict(os.environ, LAPACK_BACKEND='openblas', OPENBLAS_NUM_THREADS='3', OMP_NUM_THREADS='3',
               VECLIB_MAXIMUM_THREADS='3', OPENBLAS_LIBRARY=lib)
    inputs = Path(args.inputs)
    out = []
    for c in json.loads((inputs / 'cases.json').read_text()):
        if c['bits'] != 64:
            continue
        n, family = c['n'], c['family']
        if family == 'Frank':
            f2 = sum((j + 1) * (n - j) ** 2 for j in range(n)) + sum(k * k for k in range(1, n)); lf = math.lgamma(n) / math.log(10)
            out.append(dict(n=n, family=family, source_case=c['id'], frobenius_squared_exact=str(f2),
                            log10_K_lower=lf + .5 * math.log10(f2), log10_K_upper=lf + .5 * math.log10(f2) + math.log10(2 * n),
                            bound_formula='sqrt(F2)*(n-1)! <= K <= 2*n*sqrt(F2)*(n-1)!', premise_false_both_precisions=True,
                            method='Analytic factorial lower/upper bound; displayed logarithms are approximations, not outward decimal intervals. No floating inverse or spurious condition estimate.'))
            continue
        p = subprocess.run([str(exe), str(inputs / c['raw']), str(n), family], env=env, capture_output=True, text=True, timeout=300)
        assert p.returncode == 0, (c['id'], p.returncode, p.stderr)
        r = json.loads(p.stdout)
        r.update(family=family, source_case=c['id'], raw_sha256=c['raw_sha256'],
                 method='Two deterministic inverse-power iterations using double LU and transpose solves, or stable analytic bidiagonal inverse/adjoint for Wilkinson; estimates, not certified upper bounds. K_lower uses outward scalar residual enclosures. Grcar additionally has an outward inverse-residual upper bound.')
        for bits in (32, 64):
            u = Fraction(1, 2 ** (24 if bits == 32 else 53)); lower = 4 * n * u * Fraction(r['K_lower'])
            r[f'q_lower_{bits}'] = str(lower); r[f'premise_excluded_{bits}'] = lower >= 1
            est = max(r['K_estimates']); q = float(4 * n * u) * est
            r[f'q_estimate_{bits}'] = q; r[f'bound_estimate_{bits}'] = q / (1 - q) if q < 1 else None
            if 'K_upper' in r:
                upper = 4 * n * u * Fraction(r['K_upper'])
                r[f'q_upper_{bits}'] = str(upper); r[f'premise_certified_{bits}'] = upper < 1
                r[f'bound_upper_{bits}'] = str(upper / (1 - upper)) if upper < 1 else None
        out.append(r); print(c['id'], r['K_estimates'], r.get('K_upper'), flush=True)
    Path(args.out).write_text(json.dumps(dict(status='PASS', cases=out, scope='Original28 distinct matrices shared by the two precisions. Estimates are not proof of premise. Bounds are conditional on IEEE round-to-nearest/correct FMA/sqrt and the reviewed native source, not formal compiled-code proofs.'), indent=2) + '\n')

if __name__ == '__main__':
    main()
