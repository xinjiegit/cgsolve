#!/usr/bin/env python3
"""Generate the 56 test systems (7 families x 4 sizes x float32/float64).

For each family and n, an integer matrix Z and an independently seeded x_* in {-1,1}^n
are drawn; the stored system is A = 2^{-s} Z, b = 2^{-s} Z x_*, exactly representable in
both precisions (max absolute integer row sum < 2^24; checked in integer arithmetic).
The same integer matrix is used for float32 and float64.

Output (in <out_dir>):
  <n>_<Family>_<bits>.raw   column-major A followed by b, little-endian working words
  <n>_<Family>_truth.i8     x_* as little-endian int64
  cases.json                metadata (shift s, hashes); paths are relative to <out_dir>

Requires NumPy 2.2.6: the random streams of numpy.random.default_rng are only
guaranteed reproducible for a fixed NumPy version.
Usage: python3 generate.py <out_dir> [--check SHA256SUMS]
"""
import argparse, hashlib, json
from pathlib import Path
import numpy as np

if np.__version__ != '2.2.6':
    raise SystemExit(f'NumPy 2.2.6 is required for bit-identical inputs (found {np.__version__})')

SIZES = (1025, 2400, 4097, 5777)
FAMILIES = {'Gaussian': 1, 'Rademacher': 2, 'DenseDD': 3, 'BandDD': 7, 'Frank': 5, 'Grcar': 6, 'Wilkinson': 4}
SEED_MATRIX, SEED_TRUTH = 202610200413, 202610200701

def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for chunk in iter(lambda: f.read(8 << 20), b''):
            h.update(chunk)
    return h.hexdigest()

def integer_system(n, family):
    code = FAMILIES[family]
    rng = np.random.default_rng(np.random.SeedSequence([SEED_MATRIX, n, code]))
    tr = np.random.default_rng(np.random.SeedSequence([SEED_TRUTH, n, code, 1]))
    truth = 2 * tr.integers(0, 2, size=n, dtype=np.int64) - 1
    if code == 1:    # Gaussian: entries 2*round(256 N(0,1)), +1 on the diagonal
        z = (2 * np.rint(256 * rng.standard_normal((n, n)))).astype(np.int64); z[np.diag_indices(n)] += 1; s = 9
    elif code in (2, 3, 7):
        z = 4 * rng.integers(0, 2, size=(n, n), dtype=np.int64) - 2
        if code == 2:  # Rademacher: entries +-2, +1 on the diagonal
            z[np.diag_indices(n)] += 1; s = 1
        else:          # symmetric, strictly diagonally dominant; band: half-bandwidth n//4
            z = np.tril(z, -1)
            if code == 7:
                for i in range(n):
                    z[i, :max(0, i - n // 4)] = 0
            z += z.T.copy(); z[np.diag_indices(n)] = 4 * n - 3
            s = (4 * n - 1).bit_length() if code == 3 else n.bit_length() + 2
    elif code == 5:  # Frank
        z = np.empty((n, n), dtype=np.int64)
        for i in range(n):
            z[i] = n - np.maximum(i, np.arange(n)); z[i, :max(0, i - 1)] = 0
        s = 0
    elif code == 6:  # Grcar: 1 on the diagonal and three superdiagonals, -1 on the subdiagonal
        z = np.zeros((n, n), dtype=np.int64)
        for i in range(n):
            z[i, i:min(n, i + 4)] = 1
        z[np.arange(1, n), np.arange(n - 1)] = -1; s = 0
    else:            # Wilkinson: 1 on the diagonal and last column, -1 below the diagonal
        z = -np.tril(np.ones((n, n), dtype=np.int64), -1); z[np.diag_indices(n)] = 1; z[:, -1] = 1; s = 0
    mass = int(np.abs(z).sum(axis=1).max())
    assert mass < 2**24 and n < 2**15
    return z, truth, s, mass

def write_case(out, n, family):
    z, truth, s, mass = integer_system(n, family)
    rhs = z @ truth
    truth_name = f'{n}_{family}_truth.i8'
    truth.astype('<i8').tofile(out / truth_name)
    cases = []
    for bits in (32, 64):
        dtype = np.dtype('<f4' if bits == 32 else '<f8')
        cid = f'{n}_{family}_{bits}'; raw = out / (cid + '.raw')
        a = np.ldexp(z.astype(dtype), -s); b = np.ldexp(rhs.astype(dtype), -s)
        with open(raw, 'wb') as f:
            a.T.tofile(f); b.tofile(f)       # a.T row-major == a column-major
        del a
        # Exactness: the stored words reproduce Z and Z x_* exactly.
        saved = np.memmap(raw, dtype=dtype, mode='r'); A = saved[:n * n].reshape((n, n), order='F'); B = saved[n * n:]
        for first in range(0, n, 64):
            block = np.ldexp(A[first:first + 64].astype(np.float64), s); zi = block.astype(np.int64)
            assert np.array_equal(block, zi) and np.array_equal(zi, z[first:first + 64])
        assert np.array_equal(np.ldexp(B.astype(np.float64), s), rhs)
        del saved, A, B
        cases.append(dict(id=cid, n=n, family=family, bits=bits, shift=s, raw=raw.name, raw_sha256=sha(raw),
                          truth=truth_name, truth_sha256=sha(out / truth_name), row_mass_max=mass))
    return cases

def main():
    p = argparse.ArgumentParser(); p.add_argument('out'); p.add_argument('--check')
    args = p.parse_args()
    out = Path(args.out); out.mkdir(parents=True, exist_ok=True)
    cases = []
    for n in SIZES:
        for family in FAMILIES:
            cases += write_case(out, n, family)
            print(f'n={n} {family}', flush=True)
    (out / 'cases.json').write_text(json.dumps(cases, indent=1) + '\n')
    if args.check:
        expected = dict(line.split()[::-1] for line in Path(args.check).read_text().splitlines() if line.strip())
        actual = {c['raw']: c['raw_sha256'] for c in cases} | {c['truth']: c['truth_sha256'] for c in cases}
        bad = sorted(k for k in expected if actual.get(k) != expected[k])
        if bad or set(actual) != set(expected):
            raise SystemExit(f'hash mismatch: {bad or "file sets differ"}')
        print(f'all {len(expected)} files match {args.check}')

if __name__ == '__main__':
    main()
