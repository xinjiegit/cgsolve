#!/usr/bin/env python3
"""Numbers of the column-order study quoted in the paper (Section 5.1, 5.2 and Remark rem:solver-options).

Reads results/apple/column_order/accuracy.json (run.py), and the analyses of the measured campaign
(results/apple/comparisons.json) and of the campaign without the column sort
(results/apple/column_order/comparisons.json, from run_campaign.py + analyze.py with
CG_PLAN=experiments/apple/column_order/plan.json). Writes paper_numbers.json.

Usage: python3 summarize.py [--results results/apple]
"""
import argparse, json, math
from pathlib import Path
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]

def gm(v):
    return math.exp(sum(map(math.log, v)) / len(v))

def err(e):
    return None if e is None else e['relative_error']

def cases(p):
    c = json.loads(Path(p).read_text())
    return {d['case_id']: d for d in (c if isinstance(c, list) else c['cases'])}

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--results', default=str(REPO / 'results/apple'))
    res = Path(ap.parse_args().results)
    acc = [r for r in json.loads((res / 'column_order/accuracy.json').read_text())['systems'] if r['family'] == 'Wilkinson']
    with_sort, without = cases(res / 'comparisons.json'), cases(res / 'column_order/comparisons.json')
    out = dict(wilkinson_accuracy={}, wilkinson_speed={}, controls={})
    for b in (32, 64):
        rows = [r for r in acc if r['bits'] == b]
        ours_sorted = [err(r['ours_sorted']) for r in rows]; ours_nat = [err(r['ours_natural']) for r in rows]
        qr_sorted = [err(r['qr_sorted']) for r in rows]; qr_nat = [err(r['qr_natural']) for r in rows]
        out['wilkinson_accuracy'][f'float{b}'] = dict(
            ours_with_sort=[min(ours_sorted), max(ours_sorted)],
            ours_without_sort=[min(ours_nat), max(ours_nat)],
            lu_without_sort_failures=sum(err(r['lu_natural']) is None for r in rows),
            lu_with_sort_exact=sum(err(r['lu_sorted']) == 0 for r in rows),
            qr_improvement_from_sort=[min(a / s for a, s in zip(qr_nat, qr_sorted)), max(a / s for a, s in zip(qr_nat, qr_sorted))],
            qr_with_sort_less_accurate_than_ours=all(q > o for q, o in zip(qr_sorted, ours_sorted)),
            systems=len(rows))
        wk = [k for k, d in with_sort.items() if d['family'] == 'Wilkinson' and d['bits'] == b]
        slow = [without[k]['timing'][p]['ours_s'] / with_sort[k]['timing'][p]['ours_s'] for k in wk for p in ('primary', 'repeat')]
        qr_ratio_large = [without[k]['timing'][p]['qr_ratio'] for k in wk if with_sort[k]['n'] >= 2400 for p in ('primary', 'repeat')]
        out['wilkinson_speed'][f'float{b}'] = dict(
            ours_time_without_over_with_sort_geomean=gm(slow), range=[min(slow), max(slow)],
            ours_over_fastest_qr_without_sort_n_ge_2400=[min(qr_ratio_large), max(qr_ratio_large)])
    # Controls: the vendor baselines and the unsorted families must time the same in both campaigns.
    for label, keep in (('fastest_qr', lambda d: True), ('ours_band_grcar_frank', lambda d: d['family'] in ('BandDD', 'Grcar', 'Frank'))):
        key = 'qr_s' if label == 'fastest_qr' else 'ours_s'
        r = [without[k]['timing'][p][key] / d['timing'][p][key] for k, d in with_sort.items() if keep(d) for p in ('primary', 'repeat')]
        out['controls'][label + '_time_ratio_geomean'] = gm(r)
    r = [without[k]['timing'][p]['lu_s'] / d['timing'][p]['lu_s'] for k, d in with_sort.items() for p in ('primary', 'repeat') if d['timing'][p]['lu_s'] and without[k]['timing'][p]['lu_s']]
    out['controls']['lu_time_ratio_geomean'] = gm(r)
    (res / 'column_order/paper_numbers.json').write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps(out, indent=2))

if __name__ == '__main__':
    main()
