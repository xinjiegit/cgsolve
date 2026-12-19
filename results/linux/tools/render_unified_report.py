#!/usr/bin/env python3
"""Render a unified Linux CSG report from pinned recorded QR and LU data.

No solver, library, benchmark or archived executable is run.  Every timing
ratio pairs the two methods in its own recorded session and timing boundary.
"""
from pathlib import Path
import argparse
import base64
import collections
import csv
from decimal import Decimal
from fractions import Fraction
import hashlib
import html
import io
import json
import math
import os
import resource
import re
import signal
import statistics

# Actual new-output digests are mandatory CLI inputs; no historical timing pin is reused.
EXPECTED = {}
TIMING_EPOCH = 'linux_nohaar_paper_20261212_v1'

ROLE = {
    'current_CSG': 'QR-selected CSG',
    'previous_CSG': 'CSG reference policy',
    'Householder_MKL2026': 'oneMKL 2026.2 QR',
    'Householder_AOCL532': 'AOCL 5.3.2 QR',
    'Householder_SciPy_OpenBLAS030': 'SciPy OpenBLAS 0.3.30 QR',
    'Householder_OpenBLAS020': 'System OpenBLAS 0.3.20 QR',
    'Householder_OpenBLAS034_Threads64': 'Built OpenBLAS 0.3.34 QR',
    'main_QR': 'Per-case fastest measured QR',
}
VIEWS = {'all7': 'All six non-Frank families', 'dense3': 'Dense three',
         'structured3_without_Frank': 'Structured excluding Frank', 'Frank': 'Frank alone'}
DENSE = {'gaussian', 'rademacher', 'dense_dd'}
STRUCTURED = {'band_dd', 'grcar', 'wilkinson'}
CASE_FIELDS = ['source_run', 'population', 'session', 'boundary', 'precision', 'n', 'family',
               'input_seed', 'case_id', 'csg_policy', 'reference', 'csg_ms', 'reference_ms',
               'time_ratio', 'timing_valid_pair', 'speed_result', 'csg_forward_error',
               'reference_forward_error', 'accuracy_result', 'csg_backward_error',
               'reference_backward_error', 'error_model', 'csg_record', 'reference_record']
SUMMARY_FIELDS = ['source_run', 'population', 'session', 'boundary', 'precision', 'n', 'view',
                  'csg_policy', 'reference', 'attempted_pairs', 'valid_pairs', 'failed_pairs',
                  'csg_mean_ms', 'reference_mean_ms', 'Q_mean_times', 'paired_A', 'paired_G',
                  'csg_faster', 'ties', 'csg_slower', 'accuracy_wins', 'accuracy_ties',
                  'accuracy_losses', 'accuracy_unavailable', 'csg_forward_error',
                  'reference_forward_error', 'csg_backward_error', 'reference_backward_error']
LABELS = {'source_run': 'Comparison protocol', 'population': 'Population', 'session': 'Session',
          'boundary': 'Timing boundary', 'precision': 'Precision (bits)', 'n': 'Matrix size n',
          'family': 'Family', 'input_seed': 'Input seed index', 'case_id': 'Stored case ID',
          'csg_policy': 'CSG execution policy', 'reference': 'Reference solver',
          'csg_ms': 'CSG median (ms)', 'reference_ms': 'Reference median (ms)',
          'time_ratio': 'CSG / reference time', 'timing_valid_pair': 'Successful timing pair',
          'speed_result': 'CSG speed result', 'csg_forward_error': 'CSG forward error',
          'reference_forward_error': 'Reference forward error', 'accuracy_result': 'CSG forward-error result',
          'csg_backward_error': 'CSG backward error', 'reference_backward_error': 'Reference backward error',
          'error_model': 'Error diagnostic', 'csg_record': 'CSG source record',
          'reference_record': 'Reference source record', 'view': 'Family group',
          'attempted_pairs': 'Attempted pairs', 'valid_pairs': 'Successful pairs',
          'failed_pairs': 'Failed/unavailable pairs', 'csg_mean_ms': 'Mean CSG median (ms)',
          'reference_mean_ms': 'Mean reference median (ms)', 'Q_mean_times': 'Q: quotient of mean times',
          'paired_A': 'A: arithmetic mean of paired ratios', 'paired_G': 'G: geometric mean of paired ratios',
          'csg_faster': 'CSG faster', 'ties': 'Time ties', 'csg_slower': 'CSG slower',
          'accuracy_wins': 'CSG accuracy wins', 'accuracy_ties': 'Error ties',
          'accuracy_losses': 'CSG accuracy losses', 'accuracy_unavailable': 'Error pairs unavailable'}


def need(value, message):
    if not value:
        raise ValueError(message)


def read_pinned(root, name):
    path = root / name
    need(path.is_file() and not path.is_symlink(), 'Regular pinned source: ' + name)
    need(path.resolve().is_relative_to(root), 'Source remains inside checkout')
    before = path.stat()
    need(before.st_size <= 128 << 20, 'Finite input: ' + name)
    raw = path.read_bytes()
    after = path.stat()
    identity = lambda stat: (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns)
    need(identity(before) == identity(after), 'Stable source: ' + name)
    digest = hashlib.sha256(raw).hexdigest()
    need(digest == EXPECTED[name], 'Pinned SHA256: ' + name)
    return raw, {'path': name, 'bytes': len(raw), 'sha256': digest}


def number(value):
    value = float(value)
    need(math.isfinite(value), 'Finite numeric value')
    return value


def positive(value):
    value = number(value)
    need(value > 0, 'Strictly positive measured time')
    return value


def seconds_to_ms(value):
    return str(Decimal(str(value)) * 1000)


def as_ratio(left, right):
    return repr(positive(left) / positive(right))


def relation(left, right, names=('smaller', 'equal', 'larger')):
    return names[0] if left < right else names[2] if left > right else names[1]


def exact_squared(row):
    value = row.get('exact_squared_error')
    need(row['valid'] and value and value['state'] == 'exact', 'Valid exact squared error')
    return Fraction(int(value['numerator']), int(value['denominator']))


def accuracy_relation(left, right):
    if not (left['valid'] and right['valid']):
        return 'unavailable'
    return relation(exact_squared(left), exact_squared(right))


def empty_row(fields):
    return {field: '' for field in fields}


def qr_key(row):
    return tuple(row[field] for field in ['epoch', 'session', 'boundary', 'bits', 'n', 'family', 'replicate', 'case_id'])


def population(epoch):
    need(epoch == 'historical_final', 'Only the new historical non-Frank QR population')
    return 'Historical six non-Frank families'


def qr_cases(source):
    roles = set(ROLE) - {'main_QR'}
    need({row['role'] for row in source} == roles, 'All seven declared runtime roles')
    current = {qr_key(row): row for row in source if row['role'] == 'current_CSG'}
    need(len(current) == 6 * 4 * 2 * 2 * 2, 'Six families, four sizes, two precisions/sessions/boundaries')
    need(len(source) == len(current) * len(roles), 'Complete declared QR runtime coverage')
    need(len({(qr_key(r), r['role']) for r in source}) == len(source), 'Unique case/runtime context')
    result = []
    for ref in source:
        if ref['role'] == 'current_CSG':
            continue
        csg = current[qr_key(ref)]
        good = csg['eligible'] and ref['eligible']
        item = empty_row(CASE_FIELDS)
        item.update(source_run='Householder QR', population=population(ref['epoch']),
                    session=ref['session'], boundary=ref['boundary'], precision=str(ref['bits']), n=str(ref['n']),
                    family=ref['family'], input_seed=str(ref['replicate']), case_id=ref['case_id'],
                    csg_policy='QR-selected general CSG', reference=ROLE[ref['role']],
                    csg_ms=csg['new_ms'], reference_ms=ref['new_ms'],
                    time_ratio=as_ratio(csg['new_ms'], ref['new_ms']) if good else '',
                    timing_valid_pair='yes' if good else 'no',
                    speed_result=relation(positive(csg['new_ms']), positive(ref['new_ms']), ('faster', 'tie', 'slower')) if good else 'unavailable',
                    csg_forward_error=csg['new_forward'], reference_forward_error=ref['new_forward'],
                    accuracy_result=relation(number(csg['new_forward']), number(ref['new_forward']))
                        if good and csg['new_forward'] != '' and ref['new_forward'] != '' else 'unavailable',
                    csg_backward_error=csg['new_backward'], reference_backward_error=ref['new_backward'],
                    error_model='Native relative forward / Frobenius normwise backward diagnostics',
                    csg_record=csg['source_record'], reference_record=ref['source_record'])
        result.append(item)
    need(len(result) == len(current) * (len(roles)-1), 'Every declared QR reference/case pair retained')
    return result


def qr_source(data):
    need(data.get('environment_epoch', {}).get('timing_epoch') == TIMING_EPOCH,
         'Only the fresh no-Haar timing epoch is accepted')
    need(data.get('paper_scope', {}).get('excluded_families') == ['frank'], 'Explicit no-Frank canonical scope')
    cases = data['cases']; configs = {c['id']: c for c in data['configurations']}
    need(len(cases) == 6 * 4 * 2 and {c['family'] for c in cases} == DENSE | STRUCTURED, 'Exact 48-case paper domain')
    source = []
    for i, r in enumerate(data['case_configuration_session_rows']):
        c = configs[r['configuration']]
        role = ('current_CSG' if c['comparison_role'] == 'candidate' else 'previous_CSG') if c['side'] == 'CSG' else c['recipe']
        source.append(dict(epoch='historical_final',session=r['session'],boundary=r['boundary'],bits=r['bits'],n=r['n'],
            family=r['family'],replicate=0,case_id=r['case_id'],role=role,eligible=r['eligible_complete_finite'],
            new_ms=seconds_to_ms(r['time_seconds']) if r['time_seconds'] is not None else '',
            new_forward=repr(r['forward_error']['median']) if r['forward_error']['median'] is not None else '',
            new_backward=repr(r['backward_error']['median']) if r['backward_error']['median'] is not None else '',
            source_record='HISTORICAL_CANONICAL.json#/case_configuration_session_rows/'+str(i)))
    return source


def per_case_fastest(qr):
    backends = {ROLE[k] for k in ROLE if k.startswith('Householder_')}
    grouped = {}
    for row in qr:
        if row['reference'] not in backends:
            continue
        key = tuple(row[k] for k in ('session','boundary','precision','n','family','case_id'))
        grouped.setdefault(key, []).append(row)
    result = []
    for key, candidates in sorted(grouped.items()):
        need(len(candidates) == len(backends) and {r['reference'] for r in candidates} == backends, 'All five backends at each case/session/boundary')
        good = [r for r in candidates if r['timing_valid_pair'] == 'yes']
        if good:
            chosen = dict(min(good, key=lambda r: (positive(r['reference_ms']), r['reference'])))
            backend = chosen['reference']
        else:
            chosen = dict(candidates[0]); backend = 'unavailable_no_valid_pair'
        chosen['reference_record'] += '|fastest_backend=' + backend
        chosen['reference'] = ROLE['main_QR']
        result.append(chosen)
    return result


def lu_key(row):
    return int(row['precision']), int(row['n']), row['family']


def lu_cases(timing, accuracy):
    need(len(timing) == 224 and len(accuracy) == 232, 'Complete LU source records')
    truth = {(lu_key(row), row['method']): row for row in accuracy}
    timed = {(row['session'], lu_key(row), row['method']): row for row in timing}
    need(len(truth) == len(accuracy) and len(timed) == len(timing), 'Unique source identities')
    result = []
    for ref in timing:
        if ref['method'] != 'aocl_lu':
            continue
        key = lu_key(ref)
        specialized = key[2] == 'frank'
        csg_method = 'structural' if specialized else 'csg'
        accuracy_method = 'structural' if specialized else 'ours_selected_stored'
        csg = timed[(ref['session'], key, csg_method)]
        left = truth[(key, accuracy_method)]
        right = truth[(key, 'aocl_lu')]
        need(csg['input_hash'] == ref['input_hash'] == left['input_hash'] == right['input_hash'], 'Identical LU pair input')
        need(csg['solution_hash'] == left['solution_hash'], 'Timed CSG output matches exact accuracy source')
        need(ref['solution_hash'] == right['solution_hash'], 'Timed LU output matches exact accuracy source')
        for record in [csg, ref]:
            need(len(record['measured_seconds']) == 10, 'Ten measured LU-session calls')
            calculated = statistics.median([positive(value) for value in record['measured_seconds']])
            need(math.isclose(calculated, positive(record['median_time']), rel_tol=2e-15, abs_tol=0), 'Raw call median reproduces recorded median')
        good = bool(csg['valid'] and ref['valid'])
        need(bool(right['valid']) == bool(ref['valid']), 'LU timing and accuracy availability agree')
        item = empty_row(CASE_FIELDS)
        item.update(source_run='Pivoted LU', population='Historical seven-family suite',
                    session=ref['session'], boundary='reusable', precision=str(key[0]), n=str(key[1]), family=key[2],
                    case_id=ref['input_hash'], csg_policy='Specialized compensated Frank solver' if specialized else 'General CSG configuration timed with LU',
                    reference='Default AOCL 5.3.2 LU', csg_ms=seconds_to_ms(csg['median_time']),
                    reference_ms=seconds_to_ms(ref['median_time']),
                    time_ratio=as_ratio(csg['median_time'], ref['median_time']) if good else '',
                    timing_valid_pair='yes' if good else 'no',
                    speed_result=relation(positive(csg['median_time']), positive(ref['median_time']), ('faster', 'tie', 'slower')) if good else 'unavailable',
                    csg_forward_error=str(left['error']) if left['valid'] else '',
                    reference_forward_error=str(right['error']) if right['valid'] else '',
                    accuracy_result=accuracy_relation(left, right), csg_backward_error='', reference_backward_error='',
                    error_model='Exact rational squared relative forward error; decimal square-root display; backward error unavailable',
                    csg_record='lu_study/' + '|'.join(csg['environment']),
                    reference_record='lu_study/' + '|'.join(ref['environment']))
        result.append(item)
    need(len(result) == 112, 'Every LU case/session including failures retained')
    return result



def summarize_pairs(rows, source_run, session, bits, order, view, policy, reference):
    valid = [r for r in rows if r['timing_valid_pair'] == 'yes']
    populations = {r['population'] for r in rows}
    boundaries = {r['boundary'] for r in rows}
    need(len(populations) == len(boundaries) == 1, 'One population and timing boundary per summary')
    item = empty_row(SUMMARY_FIELDS)
    item.update(source_run=source_run, population=next(iter(populations)), session=session,
                boundary=next(iter(boundaries)), precision=bits, n=order, view=view, csg_policy=policy,
                reference=reference, attempted_pairs=str(len(rows)), valid_pairs=str(len(valid)),
                failed_pairs=str(len(rows) - len(valid)))
    if valid:
        ratios = [number(row['time_ratio']) for row in valid]
        csg_ms = statistics.mean(number(row['csg_ms']) for row in valid)
        ref_ms = statistics.mean(number(row['reference_ms']) for row in valid)
        item.update(csg_mean_ms=repr(csg_ms), reference_mean_ms=repr(ref_ms),
                    Q_mean_times=repr(csg_ms / ref_ms), paired_A=repr(statistics.mean(ratios)),
                    paired_G=repr(math.exp(statistics.mean(math.log(v) for v in ratios))),
                    csg_faster=str(sum(r['speed_result'] == 'faster' for r in valid)),
                    ties=str(sum(r['speed_result'] == 'tie' for r in valid)),
                    csg_slower=str(sum(r['speed_result'] == 'slower' for r in valid)))
    item.update(accuracy_wins=str(sum(r['accuracy_result'] == 'smaller' for r in rows)),
                accuracy_ties=str(sum(r['accuracy_result'] == 'equal' for r in rows)),
                accuracy_losses=str(sum(r['accuracy_result'] == 'larger' for r in rows)),
                accuracy_unavailable=str(sum(r['accuracy_result'] == 'unavailable' for r in rows)))
    return item


def lu_summaries(rows):
    views = [('All seven families (specialized Frank included)', lambda r: True),
             ('Non-Frank six families', lambda r: r['family'] != 'frank'),
             ('Dense three', lambda r: r['family'] in DENSE),
             ('Structured excluding Frank', lambda r: r['family'] in STRUCTURED),
             ('Frank alone (specialized)', lambda r: r['family'] == 'frank')]
    views += [(family, lambda r, f=family: r['family'] == f) for family in sorted(DENSE | STRUCTURED | {'frank'})]
    result = []
    for session in ['primary', 'repeat']:
        for bits in ['32', '64']:
            for order in ['equal_order_overall', '1025', '2400', '4097', '5777']:
                candidates = [r for r in rows if r['session'] == session and r['precision'] == bits and (order == 'equal_order_overall' or r['n'] == order)]
                for view, predicate in views:
                    selected = [r for r in candidates if predicate(r)]
                    if selected:
                        policy = 'General CSG configuration timed with LU' if all(r['family'] != 'frank' for r in selected) else 'General CSG; specialized solver for Frank'
                        result.append(summarize_pairs(selected, 'Pivoted LU', session, bits, order, view, policy, 'Default AOCL 5.3.2 LU'))
    return result


def csv_text(rows, fields):
    output = io.StringIO(newline='')
    writer = csv.DictWriter(output, fieldnames=fields, lineterminator='\n', extrasaction='raise')
    writer.writeheader()
    writer.writerows(rows)
    return output.getvalue()


def table(table_id, rows, fields, filters=()):
    escaped = html.escape
    controls = '<div class="controls" data-controls="' + table_id + '">'
    for key in filters:
        values = sorted({str(row[key]) for row in rows}, key=lambda value: (len(value), value))
        controls += '<label>' + escaped(LABELS.get(key, key)) + '<select data-key="' + key + '"><option value="">All</option>' + ''.join('<option>' + escaped(value) + '</option>' for value in values) + '</select></label>'
    controls += '<label>Find values<input type="search" aria-label="Search ' + table_id + '" placeholder="e.g. gaussian or 5777"></label><button type="button">Reset</button><span role="status" class="row-count">' + str(len(rows)) + ' / ' + str(len(rows)) + ' rows</span></div>'
    lines = [controls, '<div class="scroll" tabindex="0"><table id="' + table_id + '"><thead><tr>' + ''.join('<th>' + escaped(LABELS.get(field, field)) + '</th>' for field in fields) + '</tr></thead><tbody>']
    for row in rows:
        attrs = ''.join(' data-' + key + '="' + escaped(str(row[key]), quote=True) + '"' for key in filters)
        cells = ''.join('<td data-field="' + field + '">' + escaped(str(row[field])) + '</td>' for field in fields)
        lines.append('<tr' + attrs + '>' + cells + '</tr>')
    lines.append('</tbody></table></div>')
    return ''.join(lines)


def markdown_table(rows, fields):
    lines = ['|' + '|'.join(LABELS.get(f, f) for f in fields) + '|', '|' + '|'.join('---' for _ in fields) + '|']
    for row in rows:
        lines.append('|' + '|'.join(str(row[f]).replace('|', '\\|').replace('\n', ' ') for f in fields) + '|')
    return '\n'.join(lines)


CSS = '''
:root{color-scheme:light}*{box-sizing:border-box}body{font:16px/1.5 system-ui,sans-serif;color:#162a3c;background:#f2f5f8;margin:0;overflow-wrap:anywhere}main{max-width:1400px;margin:auto;padding:28px}h1,h2,h3{line-height:1.2;color:#123955}h1{font-size:2.1rem}h2{margin-top:38px;scroll-margin-top:12px}a{color:#075ea4}p{max-width:1100px}.notice{padding:16px;background:#e8f3ff;border:1px solid #91bce2;border-radius:8px}.limits{background:#fff4dd;border-color:#e1bc6d}nav{display:flex;gap:12px;flex-wrap:wrap;margin:20px 0}.scroll{overflow:auto;max-height:650px;border:1px solid #c9d6e1;border-radius:6px;background:white;max-width:100%;margin:12px 0 24px}table{border-collapse:collapse;width:max-content;min-width:100%;font:14px/1.4 ui-monospace,SFMono-Regular,monospace;font-variant-numeric:tabular-nums}td,th{padding:9px 12px;border-bottom:1px solid #dde4ea;white-space:nowrap;text-align:right}td:nth-child(-n+5),th:nth-child(-n+5){text-align:left}th{position:sticky;top:0;background:#163d5b;color:white;z-index:1}tbody tr:nth-child(even){background:#f1f6fa}tr[hidden]{display:none}.controls{display:flex;flex-wrap:wrap;align-items:end;gap:9px;margin-top:18px}.controls label{display:flex;flex-direction:column;font-size:13px;max-width:100%}.controls select,.controls input,.controls button,button{font:inherit;padding:7px;max-width:100%;border:1px solid #8fa9bb;border-radius:4px}.controls input{width:210px}.controls button{padding:8px}.row-count{font-size:14px}code{background:#e5edf3;padding:2px 4px}.downloads{display:flex;flex-wrap:wrap;gap:14px}footer{font-size:13px;color:#516477;margin-top:36px}@media(max-width:500px){main{padding:14px}h1{font-size:1.65rem}.scroll{max-height:520px}.controls input{width:190px}}@media print{.scroll{max-height:none;overflow:visible}.controls,nav{display:none}th{position:static}body{background:white}}
'''
JS = '''
for(const panel of document.querySelectorAll('[data-controls]')){
 const target=document.getElementById(panel.dataset.controls),rows=[...target.tBodies[0].rows],controls=[...panel.querySelectorAll('select')],search=panel.querySelector('input'),count=panel.querySelector('.row-count');
 const apply=()=>{let shown=0;const term=search.value.trim().toLowerCase();for(const row of rows){const ok=controls.every(c=>!c.value||row.dataset[c.dataset.key]===c.value)&&(!term||row.textContent.toLowerCase().includes(term));row.hidden=!ok;shown+=ok?1:0;}count.textContent=shown+' / '+rows.length+' rows';};
 for(const c of controls)c.addEventListener('change',apply);search.addEventListener('input',apply);panel.querySelector('button').addEventListener('click',()=>{for(const c of controls)c.value='';search.value='';apply();});apply();
}
'''


def grouped_summaries(rows, source_run, reference):
    views = [('All six non-Frank families', lambda r: r['family'] != 'frank'),
             ('Dense three', lambda r: r['family'] in DENSE),
             ('Structured excluding Frank', lambda r: r['family'] in STRUCTURED)]
    views += [(f, lambda r, f=f: r['family'] == f) for f in sorted(DENSE | STRUCTURED)]
    result = []
    for session in ('primary', 'repeat'):
        for bits in ('32', '64'):
            for boundary in ('reusable', 'lifecycle'):
                for order in ('equal_order_overall', '1025', '2400', '4097', '5777'):
                    candidates = [r for r in rows if r['session'] == session and r['precision'] == bits and
                                  r['boundary'] == boundary and (order == 'equal_order_overall' or r['n'] == order)]
                    for view, predicate in views:
                        selected = [r for r in candidates if predicate(r)]
                        if selected:
                            item = summarize_pairs(selected, source_run, session, bits, order, view,
                                                   'Declared general CSG policy', reference)
                            item['boundary'] = boundary
                            item['population'] = 'Historical six non-Frank families'
                            result.append(item)
    return result


def error_summary(rows):
    valid = [r for r in rows if r['accuracy_result'] != 'unavailable']
    ratios = [number(r['csg_forward_error']) / number(r['reference_forward_error']) for r in valid
              if number(r['csg_forward_error']) > 0 and number(r['reference_forward_error']) > 0]
    return dict(attempted=len(rows), valid=len(valid),
                wins=sum(r['accuracy_result'] == 'smaller' for r in rows),
                ties=sum(r['accuracy_result'] == 'equal' for r in rows),
                losses=sum(r['accuracy_result'] == 'larger' for r in rows),
                unavailable=sum(r['accuracy_result'] == 'unavailable' for r in rows),
                positive_error_ratio_pairs=len(ratios),
                geometric_mean_error_ratio=math.exp(statistics.mean(math.log(v) for v in ratios)) if ratios else None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--qr-analysis', required=True, type=Path, help='New complete HISTORICAL_CANONICAL.json')
    parser.add_argument('--qr-sha256', required=True)
    parser.add_argument('--lu-root', required=True, type=Path, help='Fresh same-campaign lu_study directory')
    parser.add_argument('--accuracy-sha256', required=True)
    parser.add_argument('--timing-sha256', required=True)
    parser.add_argument('--campaign-context', required=True, type=Path, help='Privacy-reviewed execution order, load ranges, deviations and identity checks')
    parser.add_argument('--campaign-context-sha256', required=True)
    parser.add_argument('--output', required=True, type=Path, help='Fresh dated report directory')
    args = parser.parse_args()
    output = args.output.absolute()
    need(output == output.resolve() and not output.exists(), 'Fresh canonical report destination')
    resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))
    resource.setrlimit(resource.RLIMIT_CPU, (120, 125))
    resource.setrlimit(resource.RLIMIT_FSIZE, (64 << 20, 64 << 20))
    signal.alarm(180)
    paths = {'qr_analysis': (args.qr_analysis.resolve(), args.qr_sha256),
             'lu_accuracy': (args.lu_root.resolve() / 'accuracy.json', args.accuracy_sha256),
             'lu_timing': (args.lu_root.resolve() / 'timing.json', args.timing_sha256),
             'campaign_context': (args.campaign_context.resolve(), args.campaign_context_sha256)}
    raw, pins = {}, {}
    for role, (path, digest) in paths.items():
        need(re.fullmatch('[0-9a-f]{64}', digest) is not None, 'Explicit exact new-output digest')
        need(not output.is_relative_to(path.parent), 'Do not write inside source evidence directory')
        EXPECTED[path.name] = digest
        raw[role], pin = read_pinned(path.parent, path.name)
        pins[role] = {k: v for k, v in pin.items() if k != 'path'} | {'file': path.name}
    data = json.loads(raw['qr_analysis'])
    accuracy = json.loads(raw['lu_accuracy'], parse_float=Decimal)
    timing = json.loads(raw['lu_timing'], parse_float=Decimal)
    context = json.loads(raw['campaign_context'])
    need(context.get('status') == 'COMPLETE_PRIVACY_REVIEWED', 'Explicit completed and privacy-reviewed campaign context')
    for key in ('execution_order', 'load_ranges_by_session', 'deviations', 'identity_checks'):
        need(key in context, 'Final author report requires ' + key)
    identity = context.get('campaign_identity', {})
    epoch = data.get('environment_epoch', {})
    need(identity.get('timing_epoch') == epoch.get('timing_epoch') == TIMING_EPOCH,
         'Publication context must identify the fresh timing epoch')
    expected_identity = dict(qr_analysis_sha256=args.qr_sha256,
                             qr_cohort_sha256=epoch.get('cohort_sha256'),
                             qr_execution_index_sha256=epoch.get('execution_index', {}).get('sha256'))
    for key, digest in expected_identity.items():
        need(isinstance(digest, str) and re.fullmatch('[0-9a-f]{64}', digest) is not None
             and identity.get(key) == digest, 'Exact fresh campaign identity: ' + key)
    # Context is publication data, not raw host/process metadata.
    context_text = json.dumps(context, indent=2, allow_nan=False)
    need(not re.search(r'/home/|/Users/|/ryu/|hostname|\b(?:USER|LOGNAME|HOME)\b', context_text),
         'No host identity or absolute private paths in committed context')
    qr = qr_cases(qr_source(data))
    fastest = per_case_fastest(qr)
    need(len(fastest) == 6 * 4 * 2 * 2 * 2, 'All 192 per-case fastest contexts')
    lu = lu_cases(timing, accuracy)
    summaries = grouped_summaries(fastest, 'Householder QR', ROLE['main_QR'])
    for reference in sorted({r['reference'] for r in qr}):
        summaries += grouped_summaries([r for r in qr if r['reference'] == reference], 'Householder QR', reference)
    summaries += lu_summaries(lu)
    cases = qr + fastest + lu
    headline = {'qr': [], 'lu': []}
    for session in ('primary', 'repeat'):
        whole = [r for r in fastest if r['session'] == session and r['boundary'] == 'reusable']
        need(len(whole) == 48, 'Complete separate primary/repeat paper population')
        for bits in ('32', '64'):
            selected = [r for r in whole if r['precision'] == bits]
            item = summarize_pairs(selected, 'Householder QR', session, bits, 'equal_order_overall',
                                   'All six non-Frank families', 'Declared general CSG policy', ROLE['main_QR'])
            item['fastest_backend_counts'] = dict(collections.Counter(
                r['reference_record'].split('|fastest_backend=')[-1] for r in selected))
            need(int(item['csg_faster'] or 0) + int(item['ties'] or 0) + int(item['csg_slower'] or 0) == int(item['valid_pairs']),
                 'Speed outcome partition is derived from every valid pair')
            headline['qr'].append(item)
            selected_lu = [r for r in lu if r['session'] == session and r['precision'] == bits and r['family'] != 'frank']
            need(len(selected_lu) == 24, 'All attempted non-Frank LU cases')
            item_lu = summarize_pairs(selected_lu, 'Pivoted LU', session, bits, 'equal_order_overall',
                                      'Non-Frank six families', 'General CSG timed with LU', 'Default AOCL 5.3.2 LU')
            item_lu['accuracy'] = error_summary(selected_lu)
            need(sum(item_lu['accuracy'][k] for k in ('wins','ties','losses','unavailable')) == 24,
                 'Accuracy outcome partition includes every unavailable case')
            headline['lu'].append(item_lu)
    case_csv, summary_csv = csv_text(cases, CASE_FIELDS), csv_text(summaries, SUMMARY_FIELDS)
    fields = ['session','precision','attempted_pairs','valid_pairs','csg_faster','ties','csg_slower','paired_A','paired_G']
    lu_fields = ['session','precision','attempted_pairs','valid_pairs','paired_A','paired_G','accuracy_wins','accuracy_ties','accuracy_losses','accuracy_unavailable']
    link_csv = lambda name, value: '<a download="' + name + '" href="data:text/csv;base64,' + base64.b64encode(value.encode()).decode() + '">Download ' + name + '</a>'
    content = ['<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Linux CSG without Haar</title><style>'+CSS+'</style></head><body><main>',
        '<h1>Linux compensated scaled-Givens experiments without Haar</h1>',
        '<p class="notice">Fresh primary and repeat measurements of all 48 non-Frank systems. Ratios are CSG/reference; values below one favor CSG. No first-pass clocks, held-out cases, or general-path Frank measurements are pooled into the QR study.</p>',
        '<h2>QR: fastest measured backend on each case</h2>',
        table('qr-headline', headline['qr'], fields),
        '<p>Every one of the five frozen backend configurations is measured again. The per-case minimum is a retrospective best-of-tested envelope, not a deployable prospective vendor-selection rule. The selected backend for every case is retained in reference_record and in the downloadable data.</p>',
        '<h2>LU: successful paired timings and exact accuracy</h2>',
        table('lu-headline', headline['lu'], lu_fields),
        '<pre>'+html.escape(json.dumps([{'session':r['session'],'precision':r['precision'],**r['accuracy']} for r in headline['lu']],indent=2))+'</pre>',
        '<p>Accuracy ordering compares exact rational squared errors. Error geometric means use valid pairs with both errors positive; their denominator is explicit. Failed solves remain unavailable, never accuracy wins. Timing means use successful pairs from the same LU session, with CSG timings from that LU study. Vendor-default LU thread/placement policies remain distinct from tuned QR policies.</p>',
        '<h2>What ran, host load, identity checks, and deviations</h2><pre>'+html.escape(context_text)+'</pre>',
        '<p>Measurement settings, selected threads, seeded order, warmups, complete-solve boundaries, 65°C admission and 80°C stop criteria remain those of the approved plans. Shared-host load is recorded, not an idle-machine admission test. The campaign context states the actual execution order and any deviations.</p>',
        '<p class="downloads">'+link_csv('CASE_COMPARISON.csv',case_csv)+link_csv('SUMMARY.csv',summary_csv)+'</p>',
        '<h2>Every fresh QR and LU case, including unsuccessful observations</h2>',
        table('case-results',cases,CASE_FIELDS,('source_run','session','boundary','precision','n','family','reference')),
        '<h2>Per-size and overall summaries</h2>',
        table('summary-results',summaries,SUMMARY_FIELDS,('source_run','session','boundary','precision','n','view','reference')),
        '<p>QR summaries contain six non-Frank families, dense three, structured excluding Frank, and each individual family. LU retains its specialized Frank views separately. No QR general-Frank or held-out view is constructed. Companion lifecycle clocks remain separate from reusable clocks.</p>',
        '<h2>Source identities</h2><pre>'+html.escape(json.dumps(pins,indent=2))+'</pre>',
        '<footer>Native rounding diagnostics do not establish a proof about compiled code or hardware. Sampled environment controls do not prove fixed frequency or exclude unsampled temperature excursions.</footer>',
        '<script>'+JS+'</script></main></body></html>']
    markdown = ['# Linux compensated scaled-Givens without Haar','',
        'Fresh 48-case QR primary/repeat; no Frank general path, held-out population, or first-pass timing reuse.','',
        '## Fastest measured QR per case','',markdown_table(headline['qr'],fields),'',
        '## Default AOCL LU, non-Frank','',markdown_table(headline['lu'],lu_fields),'',
        'Accuracy geometric means and valid denominators:','',json.dumps([r['accuracy'] for r in headline['lu']],indent=2),'',
        '## Actual execution, load, identity checks, deviations','',context_text,'']
    output.mkdir(parents=True)
    (output/'REPORT.html').write_text('\n'.join(content))
    (output/'FINAL_RESULTS.md').write_text('\n'.join(markdown))
    (output/'CASE_COMPARISON.csv').write_text(case_csv)
    (output/'SUMMARY.csv').write_text(summary_csv)
    receipt = dict(status='NEW_COHORT_REPORT_GENERATED_REVIEW_PENDING',inputs=pins,
                   headline=headline,case_rows=len(cases),summary_rows=len(summaries),
                   qr_scope='48 historical non-Frank systems; primary/repeat; reusable/lifecycle; no held-out',
                   lu_scope='Historical 56 systems; specialized Frank separate; same fresh campaign',
                   outputs={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in output.iterdir() if f.is_file()},
                   script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    (output/'REPORT_RECEIPT.json').write_text(json.dumps(receipt,indent=2,allow_nan=False)+'\n')
    print(json.dumps({k:v for k,v in receipt.items() if k not in ('headline','inputs','outputs')}))


if __name__ == '__main__':
    main()
