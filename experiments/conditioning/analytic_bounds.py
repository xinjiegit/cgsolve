#!/usr/bin/env python3
"""Rigorous upper bounds on K = ||A^{-1}||_2 ||A||_F for the dense dominant,
band dominant and Wilkinson test matrices (Table tab:premise).

All arithmetic is exact (Python integers and Fractions); no floating point.
Each stored matrix is A = 2^{-s} Z with Z integral, and K is invariant under
scaling, so every bound is computed from Z.

Dense and band dominant (symmetric, strictly diagonally dominant, positive diagonal):
  by Gershgorin every eigenvalue satisfies lambda >= g := min_i (z_ii - sum_{j!=i} |z_ij|) > 0,
  so sigma_min(Z) >= g and K <= ceil(sqrt(||Z||_F^2)) / g.

Wilkinson (1 on the diagonal and last column, -1 below the diagonal):
  A^{-1} = B is explicit (1-based):
    for i < n: B_ij = 0 (j < i), 1/2 (j = i), -2^{-(j-i+1)} (i < j < n), -2^{-(n-i)} (j = n);
    last row:  B_nj = 2^{-j} (j < n), 2^{-(n-1)} (j = n).
  Every row and column of |B| sums to exactly 1, so
  ||B||_2 <= sqrt(||B||_1 ||B||_inf) = 1 and K <= ceil(||A||_F).
  The identity AB = I is checked exactly for n = 2..64 below as a sanity check.

Usage: python3 -I analytic_bounds.py <cases.json> <out.json> [--check <reference.json>]
"""
import argparse, array, json, math, sys
from fractions import Fraction as F
from pathlib import Path

U = {32: F(1, 2**24), 64: F(1, 2**53)}
FAMILIES = ('DenseDD', 'BandDD', 'Wilkinson')

def ceil_sqrt(m):
    r = math.isqrt(m)
    return r if r * r == m else r + 1

def load_integer_matrix(raw, n, bits, s):
    """Column-major A (then b) in little-endian working words; returns flat column-major ints."""
    a = array.array('f' if bits == 32 else 'd')
    a.frombytes(Path(raw).read_bytes()[: a.itemsize * n * n])
    if sys.byteorder != 'little':
        a.byteswap()
    z = []
    for v in a:
        w = math.ldexp(v, s)
        if w != int(w):
            raise ValueError(f'{raw}: entry is not an integer multiple of 2^-{s}')
        z.append(int(w))
    return z

def dominant_bound(z, n):
    fro, radius, diag = 0, [0] * n, [0] * n
    for j in range(n):
        col = z[j * n:(j + 1) * n]
        for i, v in enumerate(col):
            fro += v * v
            if i == j:
                diag[i] = v
            else:
                radius[i] += abs(v)
                if j < i and v != z[i * n + j]:
                    raise ValueError('matrix is not symmetric')
    g = min(d - r for d, r in zip(diag, radius))
    if g <= 0 or min(diag) <= 0:
        raise ValueError('matrix is not strictly diagonally dominant with positive diagonal')
    return F(ceil_sqrt(fro), g)

def wilkinson_entry(i, j, n):          # 0-based indices
    return 1 if (i == j or j == n - 1) else (-1 if j < i else 0)

def wilkinson_inverse_entry(i, j, n):  # 0-based version of the formula in the docstring
    if i == n - 1:
        return F(1, 2 ** (j + 1)) if j < n - 1 else F(1, 2 ** (n - 1))
    if j < i:
        return F(0)
    if j == i:
        return F(1, 2)
    return -F(1, 2 ** (j - i + 1)) if j < n - 1 else -F(1, 2 ** (n - 1 - i))

def check_wilkinson_inverse(max_n=64):
    for n in range(2, max_n + 1):
        B = [[wilkinson_inverse_entry(i, j, n) for j in range(n)] for i in range(n)]
        for i in range(n):
            row = [wilkinson_entry(i, k, n) for k in range(n)]
            for j in range(n):
                assert sum(row[k] * B[k][j] for k in range(n)) == (i == j), (n, i, j)
        assert all(sum(abs(x) for x in r) == 1 for r in B)
        assert all(sum(abs(B[i][j]) for i in range(n)) == 1 for j in range(n))

def wilkinson_bound(z, n):
    fro = 0
    for j in range(n):
        for i in range(n):
            v = z[j * n + i]
            if v != wilkinson_entry(i, j, n):
                raise ValueError('matrix does not have the Wilkinson pattern')
            fro += v * v
    return F(ceil_sqrt(fro))

def main():
    p = argparse.ArgumentParser()
    p.add_argument('cases'); p.add_argument('out'); p.add_argument('--check')
    args = p.parse_args()
    check_wilkinson_inverse()
    here = Path(args.cases).resolve().parent
    results = []
    for c in json.load(open(args.cases)):
        if c['family'] not in FAMILIES:
            continue
        n, bits = c['n'], c['bits']
        z = load_integer_matrix(here / Path(c['raw']).name, n, bits, c['shift'])
        K = wilkinson_bound(z, n) if c['family'] == 'Wilkinson' else dominant_bound(z, n)
        q = 4 * n * U[bits] * K
        results.append(dict(case_id=c['id'], K_upper=str(K), four_n_u_K_upper=str(q),
                            conditioning_certified=q < 1,
                            forward_bound_upper=str(q / (1 - q)) if q < 1 else None))
        print(c['id'], 'K <=', float(K), ' 4nuK <=', float(q), flush=True)
    Path(args.out).write_text(json.dumps(results, indent=1) + '\n')
    if args.check:
        ref = {r['case_id']: r for r in json.load(open(args.check))}
        bad = [r['case_id'] for r in results if r['case_id'] not in ref or any(
               F(r[k]) != F(ref[r['case_id']][k]) for k in ('K_upper', 'four_n_u_K_upper'))]
        if bad or len(ref) != len(results):
            sys.exit(f'MISMATCH against {args.check}: {bad or "case count differs"}')
        print(f'all {len(results)} bounds match {args.check}')

if __name__ == '__main__':
    main()
