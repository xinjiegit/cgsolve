#!/usr/bin/env python3
"""Bit-identity checks of the solver build (no timing).

1. Default arm ("candidate", as measured) on all 56 systems: solution and exported factor
   hashes equal those recorded for the measured build (plan.json), and the structured path
   is taken exactly on the Frank systems.
2. "core" arm (Algorithm 1 only) on all 56 systems: solution and factor words equal those
   of the direct (unblocked) reference build, i.e. the blocked, multithreaded schedule
   performs exactly the rounded operations of Algorithm 1 on these inputs.

Usage: python3 check_bit_identity.py --inputs <dir with cases.json> [--build build] [--out report.json]
"""
import argparse, json, os, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import PLAN, read, load_cases, base_env, call

def solve(binary, case, arm):
    with tempfile.TemporaryDirectory() as t:
        out = Path(t) / 'x.raw'
        p = call([binary, case['raw'], case['n'], case['bits'], arm, 1, out], dict(base_env(), CG_SKIP_WARMUP='1'))
        r = json.loads(p.stdout)
    return r['solution_hashes'][-1], r['factor_hashes'][-1], r['structural'], r['status'][-1]

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--inputs', required=True)
    ap.add_argument('--build', default='build'); ap.add_argument('--out')
    args = ap.parse_args()
    build = Path(args.build); cases = load_cases(args.inputs)
    expected = {}
    for job in read(PLAN)['protocols']['primary']:
        if job['tag'] == 'ours':
            expected.setdefault(job['case'], job)
    assert len(expected) == 56
    rows, failures = [], []
    for cid in sorted(expected, key=lambda c: (cases[c]['bits'], cases[c]['n'], c)):
        c, job = cases[cid], expected[cid]
        bench = build / f'float{c["bits"]}' / 'bench'
        sol, fac, structural, status = solve(bench, c, 'candidate')
        default_ok = (status == 0 and sol == job['expected_solution'] and fac == job['expected_factor']
                      and structural == (c['family'] == 'Frank'))
        core = solve(bench, c, 'core')
        ref = solve(build / f'reference{c["bits"]}' / 'bench', c, 'core')
        core_ok = (core[0], core[1], core[3]) == (ref[0], ref[1], ref[3]) and not core[2]
        rows.append(dict(case=cid, default_matches_measured=default_ok, structural=structural, core_matches_reference=core_ok))
        print(f'{cid:20s} default:{"ok" if default_ok else "FAIL"} structural={structural!s:5s} core-vs-reference:{"ok" if core_ok else "FAIL"}', flush=True)
        if not (default_ok and core_ok):
            failures.append(cid)
    if args.out:
        Path(args.out).write_text(json.dumps(dict(status='FAIL' if failures else 'PASS', cases=rows), indent=1) + '\n')
    if failures:
        sys.exit(f'FAILED: {failures}')
    print('PASS: 56/56 default-arm solutions and factors match the measured build; 56/56 core runs match the direct reference')

if __name__ == '__main__':
    main()
