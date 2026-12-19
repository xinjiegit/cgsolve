#!/usr/bin/env python3
"""Column-order study, accuracy part (no timing).

For each system whose columns the solver sorts (Gaussian, Rademacher, dense dominant, Wilkinson):
  1. the `dump` build (release arithmetic plus a dump of the permutation P) must return exactly the
     solution and factor recorded for the measured build; it gives P;
  2. the `natural` build (no column sort) must return the solution recorded in column_order/plan.json;
  3. default Accelerate LU and QR (the paper's accuracy baselines) are run on A P, and their solutions
     are mapped back by x[P[j]] = y[j].
All errors are exact relative forward errors, as in analyze.py. Writes accuracy.json.

Usage: python3 run.py --inputs <dir with cases.json> [--build build] --out results/apple/column_order/accuracy.json
"""
import argparse, json, struct, sys, tempfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from common import REPO, PLAN, read, write, load_cases, base_env, call, exact_error

SORTED = ('Gaussian', 'Rademacher', 'DenseDD', 'Wilkinson')

def ours(bench, c, tmp, env=()):
    out = tmp / 'ours.raw'
    r = json.loads(call([bench, c['raw'], c['n'], c['bits'], 'candidate', 1, out], dict(base_env(), CG_SKIP_WARMUP='1', **dict(env))).stdout)
    status = r['status'][-1]
    return dict(solution_sha256=r['solution_hashes'][-1], factor_sha256=r['factor_hashes'][-1], status=status,
                error=exact_error(c, out) if status == 0 else None)

def permuted(c, perm, tmp):
    w = 4 if c['bits'] == 32 else 8; col = c['n'] * w; data = Path(c['raw']).read_bytes()
    p = tmp / 'AP.raw'
    p.write_bytes(b''.join(data[j * col:(j + 1) * col] for j in perm) + data[c['n'] * col:])
    return p

def unpermuted_error(c, solution, perm, tmp):
    f = 'f' if c['bits'] == 32 else 'd'; n = c['n']
    y = struct.unpack(f'<{n}{f}', Path(solution).read_bytes()); x = [0.0] * n
    for j, pj in enumerate(perm):
        x[pj] = y[j]
    q = tmp / 'x.raw'; q.write_bytes(struct.pack(f'<{n}{f}', *x))
    return exact_error(c, q)

def lu(build, c, raw, tmp):
    r = json.loads(call([build / 'baselines/lu', raw, c['n'], c['bits'], 0, tmp / 'lu'], dict(base_env(), LAPACK_BACKEND='modern')).stdout)['calls'][-1]
    return r['valid'], Path(r['solution'])

def qr(build, c, raw, tmp):
    out = tmp / 'qr.raw'
    call([build / 'baselines/standard', raw, c['n'], c['bits'], out], dict(base_env(), LAPACK_BACKEND='modern'))
    return out

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--inputs', required=True)
    ap.add_argument('--build', default=str(REPO / 'build')); ap.add_argument('--out', required=True)
    args = ap.parse_args(); build = Path(args.build); variants = build / 'column_order'
    cases = load_cases(args.inputs)
    release = {j['case']: j for j in read(REPO / 'experiments/apple/plan.json')['protocols']['primary'] if j['tag'] == 'ours'}
    natural = {j['case']: j for j in read(HERE / 'plan.json')['protocols']['primary'] if j['tag'] == 'ours'}
    rows = []
    for cid, c in sorted(cases.items(), key=lambda kv: (kv[1]['bits'], kv[1]['family'], kv[1]['n'])):
        if c['family'] not in SORTED:
            continue
        with tempfile.TemporaryDirectory() as t:
            tmp = Path(t); order = tmp / 'order.bin'
            d = ours(variants / f'dump/float{c["bits"]}/bench', c, tmp, {'CG_DUMP_ORDER': str(order)})
            assert (d['solution_sha256'], d['factor_sha256']) == (release[cid]['expected_solution'], release[cid]['expected_factor']), (cid, 'dump build differs from the measured build')
            perm = list(struct.unpack(f'<{c["n"]}Q', order.read_bytes()))
            assert sorted(perm) == list(range(c['n']))
            nat = ours(variants / f'natural/float{c["bits"]}/bench', c, tmp)
            assert (nat['solution_sha256'], nat['factor_sha256']) == (natural[cid]['expected_solution'], natural[cid]['expected_factor']), (cid, 'natural build differs from column_order/plan.json')
            row = dict(case_id=cid, family=c['family'], n=c['n'], bits=c['bits'],
                       sort_changes_order=perm != list(range(c['n'])), permutation_head=perm[:3], permutation_tail=perm[-3:],
                       ours_sorted=d['error'], ours_natural=nat['error'], ours_natural_status=nat['status'])
            for name, raw, back in (('natural', Path(c['raw']), None), ('sorted', permuted(c, perm, tmp), perm)):
                ok, sol = lu(build, c, raw, tmp)
                row[f'lu_{name}'] = (unpermuted_error(c, sol, back, tmp) if back else exact_error(c, sol)) if ok else None
                sol = qr(build, c, raw, tmp)
                row[f'qr_{name}'] = unpermuted_error(c, sol, back, tmp) if back else exact_error(c, sol)
        rows.append(row)
        print(cid, 'ok', flush=True)
    write(args.out, dict(description=__doc__.split('\n\n')[0], method='exact relative forward errors; None = failure (LU: INFO != 0 or non-finite output)', systems=rows))

if __name__ == '__main__':
    main()
