# Apple M4 Pro experiments

## Methods compared

| Tag in `plan.json` | Method | Program |
| --- | --- | --- |
| `ours` | our solver (arm `candidate`) | `build/float{32,64}/bench` |
| `qr_default` | Accelerate `GEQRF`/`ORMQR`/`TRTRS`, default settings (accuracy baseline) | `build/baselines/standard` |
| `lu_default` | Accelerate `GETRF`/`GETRS`, default settings (accuracy and LU timing) | `build/baselines/lu` |
| `qr_modern_*`, `qr_openblas_*`, `qr_armpl_*` | tuned Householder QR configurations: Accelerate, OpenBLAS or Arm Performance Libraries; `GEQRF` or `GEQRT`; requested threads; block size | `build/float{32,64}/bench` |

The tuned configurations come from an earlier tuning study and were remeasured without a new
parameter search. For every system and run, the speed baseline is the fastest of them.
Configuration tags are local to each system. The exact settings of every job are in `plan.json`.

## Protocol

- **accuracy.** Default QR and LU solve each system twice, in separate processes, and the two
  solutions must agree bit for bit. Our solver's errors come from the timing runs.
- **primary, repeat.** Every method runs on every system: one warmup, then two blocks of five timed
  solves, each block in a fresh process. The second block has no warmup and runs the methods in
  reverse order. The repeat protocol reverses the primary order.
- Before every job, inherited thread, block and library settings are removed, and each job sets
  its own (`common.py`).
- The timer covers our solver's preprocessing, elimination, factor export and back substitution,
  including internal setup and allocation. Input reset and vendor workspace creation are outside
  the timed region for all methods.
- Every call of our solver must return exactly the solution and factor words recorded in
  `plan.json`.
- Medians pool the ten timed solves of a system and method.

## Vendor libraries

Accelerate is part of macOS. The two other libraries are not redistributed. Point the following
variables at the dynamic libraries; the scripts compare their SHA-256 with the measured ones in
`plan.json`:

| Variable | Library used in the paper |
| --- | --- |
| `CG_OPENBLAS_DYLIB` | `libscipy_openblas.dylib` from the `scipy-openblas32` 0.3.34.481.3 wheel |
| `CG_ARMPL_DYLIB` | `libarmpl_lp64_mp.dylib` from Arm Performance Libraries 26.07 (flang-22) |

## Scripts

```sh
./build.sh
python3 experiments/inputs/generate.py data/inputs --check experiments/inputs/SHA256SUMS

# No timing: bit identity of the solver, and each baseline configuration's output words
python3 experiments/apple/check_bit_identity.py --inputs data/inputs
python3 experiments/apple/check_baselines.py   --inputs data/inputs

# Full campaign (7,308 solver calls; run on an otherwise idle machine)
python3 experiments/apple/run_campaign.py --inputs data/inputs --out runs/apple-1
python3 experiments/apple/analyze.py --run runs/apple-1 --inputs data/inputs --out runs/apple-1/analysis
```

`analyze.py` writes `comparisons.json`, `summary.json`, `backward_errors.json` and `REPORT.md`.
Applied to the stored records and solutions of the measured campaign, it reproduces the files in
[`results/apple/`](../../results/apple/) exactly. Computing backward errors needs NumPy. Pass
`--no-backward` to skip them.

## Harness sources ([`harness/`](harness/))

| File | Role |
| --- | --- |
| `driver.cpp` | benchmark driver: our solver (`candidate`, `core` = Algorithm 1 only, `plain` = uncompensated Frank-type solver) and the vendor QR/LU arms |
| `backend.hpp` | loads Accelerate, OpenBLAS or Arm PL at run time (`LAPACK_BACKEND`, `OPENBLAS_LIBRARY`) |
| `standard.cpp`, `lu.cpp` | default-setting accuracy baselines; `lu.cpp` also times LU |
| `exact_residual.cpp` | exact integer residual `b - A x̂` for the backward errors |

Driver environment: `QR_BLOCK` sets the `GEQRT` block size. `CG_LD_POLICY=padded` rounds the
leading dimension up to a multiple of 64 bytes before adding the usual 64-byte pad, as some tuned
configurations do. `CG_SKIP_WARMUP=1` omits the warmup.
