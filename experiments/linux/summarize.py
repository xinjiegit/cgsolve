#!/usr/bin/env python3
"""Numbers quoted in the paper's Linux appendix (app:linux), from the stored Linux results.

Reads results/linux (data/lu/{accuracy,timing}.json, data/qr/HISTORICAL_CANONICAL.json,
canonical_report/CASE_COMPARISON.csv) and writes results/linux/summary.json:
per precision, over the 48 non-Frank systems, error win counts, geometric-mean error ratios and worst
losses against AOCL default QR and LU; time win counts and geometric-mean time ratios against the
fastest measured QR backend (reusable workspace) and against AOCL default LU, per session. The QR
comparison is also made with the fastest of the ten timed calls in place of their median
('qr_fastest_call'), because the host was shared and loaded.
Errors are compared exactly, through the rational squared errors. Run from anywhere:
    python3 experiments/linux/summarize.py
"""
import collections, csv, json, math
from fractions import Fraction as Fr
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
LX = REPO / 'results' / 'linux'
ND = LX
FAM = ['gaussian', 'rademacher', 'dense_dd', 'band_dd', 'grcar', 'wilkinson']
ORD = [1025, 2400, 4097, 5777]
gm = lambda v: math.exp(sum(map(math.log, v)) / len(v))


def sq(x):
    d = x['exact_squared_error']; assert d['state'] == 'exact'
    return Fr(int(d['numerator']), int(d['denominator']))


A = {(x['family'], int(x['n']), int(x['precision']), x['method']): x for x in json.loads((ND / 'data/lu/accuracy.json').read_text())}
X = {(x['family'], int(x['n']), int(x['precision']), x['method'], x['session']): x for x in json.loads((ND / 'data/lu/timing.json').read_text())}
CALLS = json.loads((ND / 'data/qr/HISTORICAL_CANONICAL.json').read_text())['case_configuration_session_rows']
C = collections.defaultdict(dict)
for x in csv.DictReader(open(ND / 'canonical_report/CASE_COMPARISON.csv')):
    if (x['population'] == 'Historical six non-Frank families' and x['boundary'] == 'reusable' and x['family'] in FAM
            and int(x['n']) in ORD and x['reference'].endswith(' QR')
            and x['reference'] != 'Per-case fastest measured QR'):
        C[x['family'], int(x['n']), int(x['precision']), x['session']][x['reference']] = x


def fastest_call(record):
    calls = CALLS[int(record.rsplit('/', 1)[1])]['calls']; assert len(calls) == 10
    return min(c['wall_ns'] for c in calls) / 1e6


out = []
for b in (32, 64):
    row = {'bits': b, 'systems': len(FAM) * len(ORD)}
    for base in ('aocl_qr', 'aocl_lu'):
        pairs = [(f, n, A[f, n, b, 'ours_selected_stored'], A[f, n, b, base]) for f in FAM for n in ORD]
        assert all(p[2]['valid'] for p in pairs)
        valid = [p for p in pairs if p[3]['valid']]
        nonzero = [float(p[2]['error']) / float(p[3]['error']) for p in valid if sq(p[2]) > 0 and sq(p[3]) > 0]
        losses = [{'family': f, 'n': n, 'ratio': float(o['error']) / float(q['error'])} for f, n, o, q in valid if not sq(o) < sq(q)]
        row[base] = {'valid': len(valid), 'ours_smaller': sum(sq(o) < sq(q) for _, _, o, q in valid),
                     'error_ratio_geomean': gm(nonzero), 'error_ratio_pairs': len(nonzero),
                     'losses': losses, 'worst_loss_ratio': max((l['ratio'] for l in losses), default=None)}
    for s in ('primary', 'repeat'):
        qr, qr_min, fastest = [], [], collections.Counter()
        for f in FAM:
            for n in ORD:
                refs = C[f, n, b, s]; assert len(refs) == 5
                best = min(refs.values(), key=lambda x: float(x['reference_ms']))
                fastest[best['reference']] += 1
                qr.append(float(best['csg_ms']) / float(best['reference_ms']))
                qr_min.append(fastest_call(best['csg_record']) / min(fastest_call(x['reference_record']) for x in refs.values()))
        lu = [float(X[f, n, b, 'csg', s]['median_time']) / float(X[f, n, b, 'aocl_lu', s]['median_time'])
              for f in FAM for n in ORD if X[f, n, b, 'aocl_lu', s]['valid']]
        row[s] = {'qr_faster': sum(r < 1 for r in qr), 'qr_time_geomean': gm(qr), 'qr_fastest_backend': dict(fastest),
                  'qr_fastest_call': {'qr_faster': sum(r < 1 for r in qr_min), 'qr_time_geomean': gm(qr_min)},
                  'lu_valid': len(lu), 'lu_time_geomean': gm(lu)}
    out.append(row)
(LX / 'summary.json').write_text(json.dumps(out, indent=1) + '\n')
for r in out:
    q, l, p, s = r['aocl_qr'], r['aocl_lu'], r['primary'], r['repeat']
    print(f"float{r['bits']}: vs QR {q['ours_smaller']}/{q['valid']} gm {q['error_ratio_geomean']:.3f} worst {q['worst_loss_ratio'] or 0:.2f}; "
          f"vs LU {l['ours_smaller']}/{l['valid']} gm {l['error_ratio_geomean']:.3f} worst {l['worst_loss_ratio'] or 0:.2f}; "
          f"faster than QR {p['qr_faster']}/24 (repeat {s['qr_faster']}/24), gm {p['qr_time_geomean']:.3f} (repeat {s['qr_time_geomean']:.3f}); "
          f"ours/LU gm {p['lu_time_geomean']:.3f} (repeat {s['lu_time_geomean']:.3f})")
