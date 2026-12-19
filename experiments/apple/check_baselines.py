#!/usr/bin/env python3
"""Check that each vendor baseline configuration reproduces its measured output words.

For every distinct configuration in plan.json (library, routine, threads, block size, leading
dimension policy) and for default QR and LU, the first recorded job is solved once and its
solution hash is compared with results/apple/records.jsonl. No timing is measured.
Library outputs can legitimately change with a different library build; the check then
reports a mismatch rather than failing silently.
Usage: CG_OPENBLAS_DYLIB=... CG_ARMPL_DYLIB=... python3 check_baselines.py --inputs <dir> [--build build]
"""
import argparse, json, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import PLAN, REPO, read, rows, sha, load_cases, program_path, job_env, check_libraries, base_env, call

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--inputs', required=True); ap.add_argument('--build', default='build')
    ap.add_argument('--allow-library-mismatch', action='store_true'); args = ap.parse_args()
    plan = read(PLAN); cases = load_cases(args.inputs); check_libraries(plan, strict=not args.allow_library_mismatch)
    recorded = {}
    for r in rows(REPO / 'results/apple/records.jsonl'):
        recorded.setdefault((r['case_id'], r['tag'], r['protocol']), r['hashes'][-1])
    seen, failures = {}, []
    for protocol in ('accuracy', 'primary'):
        for job in plan['protocols'][protocol]:
            if job['tag'] == 'ours':
                continue
            key = (job['tag'], job['program'], job['arm'], json.dumps(job['env'], sort_keys=True), cases[job['case']]['bits'])
            if key in seen:
                continue
            c = cases[job['case']]; exe = program_path(args.build, job, c['bits'])
            env = dict(base_env(), **job_env(job, plan['libraries']), CG_SKIP_WARMUP='1')
            with tempfile.TemporaryDirectory() as t:
                target = Path(t) / 'x.raw'
                if job['program'] == 'standard':
                    call([exe, c['raw'], c['n'], c['bits'], target], env); h = sha(target)
                elif job['program'] == 'lu':
                    z = json.loads(call([exe, c['raw'], c['n'], c['bits'], 1, target], env).stdout); h = z['calls'][-1]['solution_sha256']
                else:
                    z = json.loads(call([exe, c['raw'], c['n'], c['bits'], job['arm'], 1, target], env).stdout); h = z['solution_hashes'][-1]
            ok = h == recorded[job['case'], job['tag'], protocol]
            seen[key] = ok
            print(f"{'ok  ' if ok else 'FAIL'} {protocol:8s} {job['case']:18s} {job['tag']:14s} {job['program']:8s} {job['arm'] or '':6s} "
                  f"{ {k: v for k, v in job['env'].items() if not v.startswith('${')} }", flush=True)
            if not ok:
                failures.append(key)
    if failures:
        sys.exit(f'{len(failures)} configuration(s) differ from the measured outputs')
    print(f'PASS: {len(seen)} baseline configurations reproduce their measured solution words')

if __name__ == '__main__':
    main()
