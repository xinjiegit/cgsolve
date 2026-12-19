#!/usr/bin/env python3
"""Run the Apple M4 Pro campaign of the paper (Section 5, Appendix C).

Protocol (plan.json, executed in its recorded order):
  accuracy  default Accelerate QR (GEQRF/ORMQR/TRTRS) and LU (GETRF/GETRS), each system
            solved twice in separate processes; the two solutions must agree bit for bit.
  primary,  every method (our solver, every retained tuned QR configuration, default LU)
  repeat    on every system: one warmup, then two blocks of five timed solves, each block a
            fresh process; the second block has no warmup and runs the methods in reverse
            order, and the repeat protocol reverses the primary order.
Inherited thread/library overrides are removed before every job; each job sets its own.
Our solver's solution and factor hashes must equal the recorded ones on every call.

Usage:
  CG_OPENBLAS_DYLIB=... CG_ARMPL_DYLIB=... \
  python3 run_campaign.py --inputs <dir with cases.json> --build build --out <new dir>
      [--protocols accuracy,primary,repeat] [--cases ID,ID,...] [--allow-library-mismatch]
Run on an otherwise idle machine; timing is sensitive to background load.
"""
import argparse, json, math, os, sys
from datetime import datetime, timezone
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import PLAN, read, sha, load_cases, program_path, job_env, check_libraries, base_env, call, exact_error

def run_job(job, case, protocol, index, reps, args, plan, out):
    env = base_env()
    env.update(job_env(job, plan['libraries']))
    env['CG_SKIP_WARMUP'] = str(int(job['block'] == 1))
    exe = program_path(args.build, job, case['bits'])
    target = out / 'solutions' / f'{protocol}_{index:04d}.raw'
    if job['program'] == 'standard':
        cmd = [exe, case['raw'], case['n'], case['bits'], target]
    elif job['program'] == 'lu':
        cmd = [exe, case['raw'], case['n'], case['bits'], reps, target]
    else:
        cmd = [exe, case['raw'], case['n'], case['bits'], job['arm'], reps, target]
    p = call(cmd, env)
    (out / 'logs' / f'{protocol}_{index:04d}.log').write_text(p.stdout + p.stderr)
    z = json.loads(p.stdout)
    assert z['fpcr'] == 0, 'unexpected floating-point control register'
    calls = 1 if reps == 0 else 5 if job['block'] == 1 else 6
    if job['program'] == 'standard':
        valid, hashes, wall = z['valid'], [sha(target)], []
    elif job['program'] == 'lu':
        assert len(z['calls']) == calls
        valid = all(x['valid'] for x in z['calls'])
        hashes = [x['solution_sha256'] for x in z['calls']]
        wall = [x['wall_s'] for x in z['calls'] if x['timed']]
        target = Path(z['calls'][-1]['solution'])
    else:
        assert z['qos_status'] == 0 and len(z['solution_hashes']) == calls
        valid = all(z['success']) and all(s == 0 for s in z['status'])
        hashes, wall = z['solution_hashes'], z['wall_s']
        assert valid, (case['id'], job['tag'])
        if job['tag'] == 'ours':
            assert set(hashes) == {job['expected_solution']}, (case['id'], 'solution differs from the measured build')
            assert set(z['factor_hashes']) == {job['expected_factor']}, (case['id'], 'factor differs from the measured build')
    assert sha(target) == hashes[-1]
    assert len(set(hashes)) == 1, (case['id'], job['tag'], 'nondeterministic output')
    if reps:
        assert len(wall) == 5 and all(t > 0 and math.isfinite(t) for t in wall)
    err = exact_error(case, target) if valid else None
    return dict(protocol=protocol, case_id=case['id'], bits=case['bits'], family=case['family'], n=case['n'],
                tag=job['tag'], block=job['block'], valid=bool(valid), wall_s=wall,
                solution=str(target.relative_to(out)), hashes=hashes, error=err, native=z)

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--inputs', required=True); ap.add_argument('--build', default='build')
    ap.add_argument('--out', required=True); ap.add_argument('--protocols', default='accuracy,primary,repeat')
    ap.add_argument('--cases', default=''); ap.add_argument('--allow-library-mismatch', action='store_true')
    args = ap.parse_args()
    plan = read(PLAN); cases = load_cases(args.inputs)
    check_libraries(plan, strict=not args.allow_library_mismatch)
    for c in cases.values():
        assert sha(c['raw']) == c['raw_sha256'] and sha(c['truth']) == c['truth_sha256'], c['id']
    out = Path(args.out); out.mkdir(parents=True, exist_ok=False)
    (out / 'solutions').mkdir(); (out / 'logs').mkdir()
    only = set(filter(None, args.cases.split(',')))
    meta = dict(started_utc=datetime.now(timezone.utc).isoformat(), plan_sha256=sha(PLAN),
                host=call(['sw_vers'], os.environ).stdout, hardware=call(['sysctl', '-n', 'machdep.cpu.brand_string'], os.environ).stdout.strip(),
                compiler=call(['clang++', '--version'], os.environ).stdout.splitlines()[0], protocols=args.protocols, cases=sorted(only) or 'all')
    (out / 'RUN.json').write_text(json.dumps(meta, indent=2) + '\n')
    with (out / 'records.jsonl').open('a') as records:
        for protocol in args.protocols.split(','):
            jobs = plan['protocols'][protocol]
            for i, job in enumerate(jobs):
                if only and job['case'] not in only:
                    continue
                r = run_job(job, cases[job['case']], protocol, i, 0 if protocol == 'accuracy' else 5, args, plan, out)
                records.write(json.dumps(r) + '\n'); records.flush()
                if i % 20 == 0 or i + 1 == len(jobs):
                    print(protocol, i + 1, '/', len(jobs), flush=True)
    print('done:', out)

if __name__ == '__main__':
    main()
