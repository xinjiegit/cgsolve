#!/usr/bin/env python3
"""Turn campaign records into the per-case comparisons and summaries used by the tables.

Inputs:  <run>/records.jsonl and <run>/solutions/ (from run_campaign.py), plan.json, cases.json
Outputs: <out>/comparisons.json  per system: exact errors (ours, default QR, default LU) and,
                                  per protocol, median times of ours, the fastest QR
                                  configuration (chosen per system and protocol), and default LU
         <out>/summary.json      per precision over the 48 non-Frank systems: win counts and
                                  geometric means of error and time ratios
         <out>/backward_errors.json  normwise backward errors ||b - A x||/(||A||_F ||x|| + ||b||)
                                  from exact integer residuals (needs NumPy and exact_residual)
         <out>/REPORT.md         readable summary
Medians pool the ten timed solves of the two blocks. Failed LU solves count as failures, never wins.

Usage: python3 analyze.py --run <run dir> --inputs <dir with cases.json> --out <dir>
                          [--build build] [--no-backward]
"""
import argparse, json, math, statistics, struct, sys
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import PLAN, read, write, rows, sha, load_cases, base_env, call

def gm(xs):
    return math.exp(statistics.mean(math.log(x) for x in xs)) if xs else None

def aggregate(rr, cases, run):
    agg = {}
    for protocol in ('primary', 'repeat'):
        for cid in cases:
            for tag in {r['tag'] for r in rr if r['protocol'] == protocol and r['case_id'] == cid}:
                a = [r for r in rr if r['protocol'] == protocol and r['case_id'] == cid and r['tag'] == tag]
                assert len(a) == 2 and {r['block'] for r in a} == {0, 1} and all(len(r['wall_s']) == 5 for r in a)
                assert len({h for r in a for h in r['hashes']}) == 1, (cid, tag, 'outputs differ between blocks')
                agg[protocol, cid, tag] = dict(valid=all(r['valid'] for r in a), error=a[0]['error'],
                                               median_s=statistics.median(t for r in a for t in r['wall_s']),
                                               solution=run / a[0]['solution'])
    return agg

def comparisons_of(rr, cases, agg):
    out = []
    for cid, c in cases.items():
        d = dict(case_id=cid, bits=c['bits'], family=c['family'], n=c['n'], ours_error=agg['primary', cid, 'ours']['error'])
        for tag in ('qr_default', 'lu_default'):
            a = [r for r in rr if r['protocol'] == 'accuracy' and r['case_id'] == cid and r['tag'] == tag]
            assert len(a) == 2 and a[0]['hashes'] == a[1]['hashes'], (cid, tag, 'accuracy solves differ')
            d[tag + '_error'] = a[0]['error']; d[tag + '_valid'] = a[0]['valid']
        d['timing'] = {}
        for protocol in ('primary', 'repeat'):
            own = agg[protocol, cid, 'ours']
            qs = {tag: v for (p, i, tag), v in agg.items() if p == protocol and i == cid and tag.startswith('qr_')}
            winner = min(qs, key=lambda t: qs[t]['median_s'])
            lu = agg[protocol, cid, 'lu_default']
            d['timing'][protocol] = dict(ours_s=own['median_s'], qr_s=qs[winner]['median_s'], qr_profile=winner,
                                         qr_ratio=own['median_s'] / qs[winner]['median_s'],
                                         lu_s=lu['median_s'] if lu['valid'] else None,
                                         lu_ratio=own['median_s'] / lu['median_s'] if lu['valid'] else None)
        out.append(d)
    return out

def summaries_of(comparisons):
    out = []
    for bits in (32, 64):
        cc = [c for c in comparisons if c['bits'] == bits and c['family'] != 'Frank']
        row = dict(bits=bits, cases=len(cc))
        for name in ('qr_default', 'lu_default'):
            eligible = [c for c in cc if c[name + '_valid']]; ratios = []; wins = ties = 0
            for c in eligible:
                a = Fraction(c['ours_error']['exact_relative_squared_error']); b = Fraction(c[name + '_error']['exact_relative_squared_error'])
                wins += a < b; ties += a == b
                if a > 0 and b > 0:
                    ratios.append(math.sqrt(float(a / b)))
            row[name] = dict(successful_cases=len(eligible), ours_lower_error=wins, ties=ties,
                             positive_error_ratio_cases=len(ratios), geomean_error_ratio=gm(ratios))
        for proto in ('primary', 'repeat'):
            row[proto] = dict(qr_time_geomean=gm([c['timing'][proto]['qr_ratio'] for c in cc]),
                              qr_time_wins=sum(c['timing'][proto]['qr_ratio'] < 1 for c in cc),
                              lu_time_geomean=gm([c['timing'][proto]['lu_ratio'] for c in cc if c['timing'][proto]['lu_ratio'] is not None]))
        out.append(row)
    return out

def exact_backward(case, path, ai, bi, residual_exe):
    """Exact dyadic residual and squared norms; square roots in 100-digit Decimal arithmetic."""
    import numpy as np
    x = struct.unpack('<' + str(case['n']) + ('f' if case['bits'] == 32 else 'd'), Path(path).read_bytes())
    if not all(map(math.isfinite, x)):
        return {}
    ratios = [v.as_integer_ratio() for v in x]; scale = max(q for p, q in ratios); k = scale.bit_length() - 1
    xi = [p * (scale // q) for p, q in ratios]
    truth = struct.unpack('<' + str(case['n']) + 'q', Path(case['truth']).read_bytes())
    ferr = Fraction(sum((v - t * scale) ** 2 for v, t in zip(xi, truth)), scale ** 2 * sum(t * t for t in truth))
    ma = int(np.max(np.abs(ai))); mb = int(np.max(np.abs(bi))); mx = max(map(abs, xi)); n = case['n']; ashift = case['shift']
    bound = n * ma * mx + mb * scale
    assert k < 126 and bound < 2 ** 126 and n * n * ma * ma < 2 ** 126 and n * mb * mb < 2 ** 126  # no overflow in exact_residual
    z = json.loads(call([residual_exe, case['raw'], n, case['bits'], ashift, k, path], base_env()).stdout)
    an, bn, ri = z['A_norm2_integer'], z['b_norm2_integer'], z['residual_integers']
    for i in sorted({0, n // 2, n - 1}):   # independent Python-integer audit of three residual rows
        assert ri[i] == int(bi[i]) * scale - sum(int(a) * v for a, v in zip(ai[i, :], xi))
    assert n * n * ma * ma < 2 ** 63 and n * mb * mb < 2 ** 63
    assert an == int(np.sum(ai * ai, dtype=np.int64)) and bn == sum(int(b) * int(b) for b in bi)
    r2 = Fraction(sum(v * v for v in ri), 2 ** (2 * ashift) * scale ** 2)
    a2 = Fraction(an, 2 ** (2 * ashift)); b2 = Fraction(bn, 2 ** (2 * ashift)); x2 = Fraction(sum(v * v for v in xi), scale ** 2)
    dec = lambda q: Decimal(q.numerator) / Decimal(q.denominator)
    with localcontext() as ctx:
        ctx.prec = 100
        den = dec(a2).sqrt() * dec(x2).sqrt() + dec(b2).sqrt()
        backward = dec(r2).sqrt() / den if den else Decimal(0) if r2 == 0 else Decimal('Infinity')
        error = dec(ferr).sqrt()
        result = dict(error=float(error), exact_relative_squared_error=str(ferr), backward_error=float(backward),
                      backward_error_decimal=str(backward),
                      backward_error_method='exact dyadic integer residual and squared norms; 100-digit Decimal square roots',
                      exact_residual_squared_norm=str(r2), exact_A_frobenius_squared_norm=str(a2), exact_x_squared_norm=str(x2),
                      exact_b_squared_norm=str(b2), backward_error_expression='sqrt(r2)/(sqrt(A2)*sqrt(x2)+sqrt(b2))',
                      integer_accumulator_bound=str(bound), solution_scale_exponent=k)
    result.update({key.removeprefix('exact_'): float(Fraction(v)) for key, v in list(result.items()) if key.startswith('exact_')})
    return result

def backward_errors(rr, cases, agg, run, residual_exe):
    import numpy as np
    out = []
    for count, (cid, c) in enumerate(cases.items()):
        n = c['n']
        raw = np.fromfile(c['raw'], dtype='<f4' if c['bits'] == 32 else '<f8')
        scaled = np.ldexp(raw.astype(np.float64), c['shift']); assert np.all(scaled == np.trunc(scaled))
        z = scaled.astype(np.int64); ai = z[:n * n].reshape((n, n), order='F'); bi = z[n * n:]
        truth = np.fromfile(c['truth'], dtype='<i8')
        assert n * int(np.max(abs(ai))) * int(np.max(abs(truth))) < 2 ** 63 and np.array_equal(ai @ truth, bi)
        for tag in ('ours', 'qr_default'):
            path = agg['primary', cid, 'ours']['solution'] if tag == 'ours' else \
                run / next(r['solution'] for r in rr if r['protocol'] == 'accuracy' and r['case_id'] == cid and r['tag'] == tag)
            out.append(dict(case_id=cid, method=tag, **exact_backward(c, path, ai, bi, residual_exe)))
        if count % 14 == 0:
            print('backward errors', count + 1, '/', len(cases), flush=True)
    return out

def report(summaries, comparisons):
    L = ['# Apple M4 Pro results', '',
         'Generated by `experiments/apple/analyze.py`. Ratios are ours/baseline; values below one favor our solver. '
         'The 48 non-Frank systems form the main population; Frank systems (specialized solver) are listed separately.', '',
         '| Precision | Faster than fastest QR (primary / repeat) | Time ratio ours/QR, geometric mean (P / R) | Time ratio ours/default LU (P / R) |',
         '| --- | ---: | ---: | ---: |']
    for s in summaries:
        L.append(f"| float{s['bits']} | {s['primary']['qr_time_wins']}/24 / {s['repeat']['qr_time_wins']}/24 | "
                 f"{s['primary']['qr_time_geomean']:.4f} / {s['repeat']['qr_time_geomean']:.4f} | "
                 f"{s['primary']['lu_time_geomean']:.4f} / {s['repeat']['lu_time_geomean']:.4f} |")
    L += ['', '| Precision | Accuracy baseline | Ours smaller error | Ties | Geometric mean error ratio (both errors nonzero) | Pairs |',
          '| --- | --- | ---: | ---: | ---: | ---: |']
    for s in summaries:
        for name in ('qr_default', 'lu_default'):
            a = s[name]
            L.append(f"| float{s['bits']} | {name} | {a['ours_lower_error']}/{a['successful_cases']} | {a['ties']} | {a['geomean_error_ratio']:.5g} | {a['positive_error_ratio_cases']} |")
    for scope in ('Main (non-Frank) systems', 'Frank systems'):
        L += ['', f'## {scope}', '', 'Times are primary-run medians in milliseconds.', '',
              '| System | Ours error | Default QR error | Default LU error | Ours ms | Fastest QR ms | QR ratio P / R | LU ratio P / R | Fastest QR P / R |',
              '| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |']
        for c in comparisons:
            if (c['family'] == 'Frank') != (scope == 'Frank systems'):
                continue
            p, r = c['timing']['primary'], c['timing']['repeat']
            lu = f"{p['lu_ratio']:.4f} / {r['lu_ratio']:.4f}" if p['lu_ratio'] is not None and r['lu_ratio'] is not None else 'fails'
            le = f"{c['lu_default_error']['relative_error']:.5e}" if c['lu_default_valid'] else 'fails'
            L.append(f"| {c['case_id']} | {c['ours_error']['relative_error']:.5e} | {c['qr_default_error']['relative_error']:.5e} | {le} | "
                     f"{1000 * p['ours_s']:.3f} | {1000 * p['qr_s']:.3f} | {p['qr_ratio']:.4f} / {r['qr_ratio']:.4f} | {lu} | {p['qr_profile']} / {r['qr_profile']} |")
    return '\n'.join(L) + '\n'

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--run', required=True); ap.add_argument('--inputs', required=True)
    ap.add_argument('--out', required=True); ap.add_argument('--build', default='build'); ap.add_argument('--no-backward', action='store_true')
    args = ap.parse_args()
    run = Path(args.run).resolve(); out = Path(args.out); out.mkdir(parents=True, exist_ok=True)
    rr = rows(run / 'records.jsonl'); plan = read(PLAN); all_cases = load_cases(args.inputs)
    cases = {}
    for job in plan['protocols']['primary']:   # plan order, as in the measured report
        cases.setdefault(job['case'], all_cases[job['case']])
    for r in rr:
        if 'qos_status' in r['native']:
            assert r['native']['qos_status'] == 0
        assert sha(run / r['solution']) == r['hashes'][-1], r['solution']
    agg = aggregate(rr, cases, run)
    comparisons = comparisons_of(rr, cases, agg); summaries = summaries_of(comparisons)
    write(out / 'comparisons.json', comparisons); write(out / 'summary.json', summaries)
    if not args.no_backward:
        write(out / 'backward_errors.json', backward_errors(rr, cases, agg, run, Path(args.build) / 'baselines' / 'exact_residual'))
    (out / 'REPORT.md').write_text(report(summaries, comparisons))
    print(json.dumps(summaries, indent=2))

if __name__ == '__main__':
    main()
