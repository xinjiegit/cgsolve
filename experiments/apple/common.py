"""Shared helpers for the Apple M4 Pro experiment scripts."""
import hashlib, json, math, os, struct, subprocess
from fractions import Fraction
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
# CG_PLAN selects another plan, e.g. experiments/apple/column_order/plan.json (solver without the column sort).
PLAN = Path(os.environ['CG_PLAN']).resolve() if os.environ.get('CG_PLAN') else REPO / 'experiments' / 'apple' / 'plan.json'

def read(p):
    return json.loads(Path(p).read_text())

def write(p, value):
    Path(p).write_text(json.dumps(value, indent=2, allow_nan=False) + '\n')

def rows(p):
    return [json.loads(s) for s in Path(p).read_text().splitlines() if s.strip()]

def sha(p):
    h = hashlib.sha256()
    with Path(p).open('rb') as f:
        for b in iter(lambda: f.read(4 << 20), b''):
            h.update(b)
    return h.hexdigest()

def load_cases(inputs):
    """cases.json written by experiments/inputs/generate.py; paths made absolute."""
    inputs = Path(inputs).resolve()
    cases = {}
    for c in read(inputs / 'cases.json'):
        c = dict(c, raw=str(inputs / c['raw']), truth=str(inputs / c['truth']))
        cases[c['id']] = c
    return cases

def program_path(build, job, bits):
    build = Path(build)
    if job['program'] == 'bench':
        return build / f'float{bits}' / 'bench'
    return build / 'baselines' / job['program']

def job_env(job, libraries):
    """Resolve ${CG_OPENBLAS_DYLIB} / ${CG_ARMPL_DYLIB} from the environment."""
    env = {}
    for k, v in job.get('env', {}).items():
        if v.startswith('${') and v.endswith('}'):
            name = v[2:-1]
            path = os.environ.get(name)
            if not path:
                raise SystemExit(f'set {name} to the path of: {libraries[name]["name"]}')
            env[k] = path
        else:
            env[k] = v
    return env

def check_libraries(plan, strict=True):
    for name, lib in plan['libraries'].items():
        if 'sha256' not in lib or name not in os.environ:
            continue
        actual = sha(os.environ[name])
        if actual != lib['sha256']:
            msg = f'{name}: sha256 {actual} differs from the measured library {lib["sha256"]}'
            if strict:
                raise SystemExit(msg + ' (use --allow-library-mismatch to continue)')
            print('warning:', msg)

def override(k):
    """Inherited settings removed before every job, as in the measured campaign."""
    return ('THREAD' in k.upper() or k.startswith(('OMP_', 'KMP_', 'GOMP_', 'VECLIB_', 'OPENBLAS_', 'MKL_', 'BLIS_'))
            or k in ('QR_BLOCK', 'LAPACK_BACKEND', 'OPENBLAS_LIBRARY', 'DYLD_INSERT_LIBRARIES', 'CG_LD_POLICY', 'CG_SKIP_WARMUP'))

def base_env():
    env = {k: v for k, v in os.environ.items() if not override(k)}
    env['PYTHONDONTWRITEBYTECODE'] = '1'
    return env

def call(cmd, env, timeout=600):
    p = subprocess.run(list(map(str, cmd)), env=env, text=True, capture_output=True, timeout=timeout)
    if p.returncode:
        raise RuntimeError(f'{cmd}: exit {p.returncode}\n{p.stdout}\n{p.stderr}')
    return p

def exact_error(case, path):
    """Exact relative squared forward error ||x - x_*||^2 / ||x_*||^2 as a rational."""
    n = case['n']
    values = struct.unpack('<' + str(n) + ('f' if case['bits'] == 32 else 'd'), Path(path).read_bytes())
    if not all(math.isfinite(v) for v in values):
        return None
    truth = struct.unpack('<' + str(n) + 'q', Path(case['truth']).read_bytes())
    ratios = [x.as_integer_ratio() for x in values]
    scale = max(q for _, q in ratios)
    squared = Fraction(sum((p * (scale // q) - t * scale) ** 2 for (p, q), t in zip(ratios, truth)),
                       scale * scale * sum(t * t for t in truth))
    return dict(exact_relative_squared_error=str(squared), relative_error=math.sqrt(float(squared)))
