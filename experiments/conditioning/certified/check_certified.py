#!/usr/bin/env python3
"""Small independent high-precision checks of condition_v2 (requires mpmath).

Nine small Diagonal/Grcar/Wilkinson matrices are compared with 70-digit SVDs (lower bound,
estimate, Grcar upper bound); the Frank inverse first-column formula is checked exactly for
n = 2..9. These are diagnostics of the method, not benchmark problems.
Usage: CG_OPENBLAS_DYLIB=... python3 check_certified.py [--build build]
"""
import argparse, json, math, os, struct, subprocess, sys, tempfile
from pathlib import Path
import mpmath as mp

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--build', default='build'); args = ap.parse_args()
    exe = Path(args.build) / 'conditioning' / 'condition_v2'
    lib = os.environ.get('CG_OPENBLAS_DYLIB') or sys.exit('set CG_OPENBLAS_DYLIB')
    env = dict(os.environ, LAPACK_BACKEND='openblas', OPENBLAS_NUM_THREADS='3', OMP_NUM_THREADS='3', OPENBLAS_LIBRARY=lib)
    mp.mp.dps = 70
    with tempfile.TemporaryDirectory() as tmp:
        for n in (2, 5, 9):
            for family in ('Diagonal', 'Grcar', 'Wilkinson'):
                if family == 'Diagonal': a = [[float(i + 1) if i == j else 0. for j in range(n)] for i in range(n)]
                elif family == 'Grcar': a = [[1. if i <= j <= i + 3 else -1. if i == j + 1 else 0. for j in range(n)] for i in range(n)]
                else: a = [[1. if i == j or j == n - 1 else -1. if i > j else 0. for j in range(n)] for i in range(n)]
                path = Path(tmp) / f'{family}_{n}.raw'
                path.write_bytes(struct.pack('<' + 'd' * (n * n), *[a[i][j] for j in range(n) for i in range(n)]))
                v = json.loads(subprocess.run([str(exe), str(path), str(n), family], env=env, capture_output=True, text=True, check=True).stdout)
                s = mp.svd(mp.matrix(a), compute_uv=False); K = mp.sqrt(sum(mp.mpf(x) ** 2 for row in a for x in row)) / min(s)
                assert mp.mpf(v['K_lower']) <= K
                assert abs(max(v['K_estimates']) / float(K) - 1) < 1e-6
                if 'K_upper' in v:
                    assert mp.mpf(v['K_upper']) >= K and v['inverse_residual_norm_upper'] < 1
    for n in range(2, 10):
        a = mp.matrix([[n - max(i, j) if i <= j + 1 else 0 for j in range(n)] for i in range(n)]); inv = a ** -1
        column = [(-1) ** i * math.factorial(n - 1) // math.factorial(n - 1 - i) for i in range(n)]
        assert all(sum((n - max(i, j) if i <= j + 1 else 0) * column[j] for j in range(n)) == (1 if i == 0 else 0) for i in range(n))
        assert max(abs(inv[i, 0] - column[i]) for i in range(n)) < mp.mpf('1e-55')
        s = mp.svd(inv, compute_uv=False); assert math.factorial(n - 1) <= max(s) <= 2 * n * math.factorial(n - 1)
    print('PASS: 9 high-precision condition checks; Frank inverse formula n = 2..9')

if __name__ == '__main__':
    main()
