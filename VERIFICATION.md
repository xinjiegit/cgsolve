# Verification of this release

Each check can be rerun with the commands shown. The Apple M4 Pro results were measured on
2026-12-11 with the release build (macOS 26.5, Apple clang 21.0.0). Rows marked (2026-12-18) or
(2026-12-19) were rerun from this repository with the release build; NumPy 2.2.6 under Python 3.13.

| Check | Command | Result |
| --- | --- | --- |
| Inputs regenerate byte for byte | `python3 experiments/inputs/generate.py data/inputs --check experiments/inputs/SHA256SUMS` | 84/84 files (56 systems, 28 true solutions) match (rerun 2026-12-11 and 2026-12-18) |
| API tests, both trees | `build/tests/api_test32`, `build/tests/api_test64` | pass (rerun 2026-12-18) |
| Release solver = measured build | `python3 experiments/apple/check_bit_identity.py --inputs data/inputs` | 56/56 solution and factor hashes match `plan.json`; structured path taken on exactly the 8 Frank systems (rerun 2026-12-18) |
| Blocked schedule = Algorithm 1 | same script, `core` arm vs `build/reference*/bench` | 56/56 solution and factor words identical (rerun 2026-12-18) |
| Same under UndefinedBehaviorSanitizer | `./build.sh ubsan`, then the two checks above with `--build build-ubsan` | pass, no sanitizer reports (rerun 2026-12-11) |
| Baseline configurations | `python3 experiments/apple/check_baselines.py --inputs data/inputs` (vendor libraries matching the SHA-256 in `plan.json`) | 16/16 configurations (default QR and LU, every tuned QR configuration) reproduce their measured solution words (2026-12-19) |
| Full campaign | `run_campaign.py --inputs data/inputs --out runs/apple-1` (vendor libraries matching the SHA-256 in `plan.json`) | 1,512/1,512 jobs; every call of our solver returned the expected solution and factor words |
| Analysis | `analyze.py` on the campaign's `records.jsonl` and saved solutions | produced `comparisons.json`, `summary.json`, `backward_errors.json` and `REPORT.md` in `results/apple/`; rerun on 2026-12-18 from the stored campaign, all four byte-identical |
| Paper tables | `python3 tables/make_tables.py` | asserts the counts quoted in the paper (Apple: 43/48 and 40/40 smaller errors than QR and LU, 41/48 faster than QR in each run; Linux: 38/48 and 40/40, 23/48 faster in each run); all 11 `.tex` tables match the manuscript's (2026-12-18) |
| Figures 2 and 3 | `python3 tables/make_intro_figures.py results/apple <out>` | both figure files byte-identical to the manuscript's (2026-12-18) |
| Column-order study (2026-12-12) | `experiments/apple/column_order/` (see its README) | variant builds from patched copies; `natural` binaries byte-identical to those measured. `check_bit_identity.py` with `CG_PLAN=experiments/apple/column_order/plan.json --build build/column_order/natural`: 56/56 match, 56/56 core = reference. `run.py`: 32/32 sorted-family systems, `dump` build = measured build, `natural` build = its plan. Campaign 1,512/1,512 jobs; controls (vendor QR and LU, our band dominant/Grcar/Frank times) within 0.3% of the measured campaign by geometric mean. `summarize.py` reproduces `paper_numbers.json` byte for byte (2026-12-18) |
| Analytic bounds on K | `analytic_bounds.py ... --check` | 24/24 identical to the bounds used in the paper; `analytic_bounds.json` byte-identical (2026-12-19) |
| Certified bounds on K | `certified/run_certified.py`, `certified/check_certified.py` | `certified.json` byte-identical for all 28 matrices; 9 high-precision checks and the Frank inverse formula pass (2026-12-19) |
| κ₂ | `svd/run_svd.py` | `svd.json` reproduced byte for byte; κ₂ for all 28 matrices as in the paper (2026-12-19) |
| Lean formalization | `cd proof && lake build` | all 70 modules built with warnings as errors (2026-12-18, 6 minutes with prebuilt mathlib); `Audit.lean` and `AlignmentAudit.lean` pass with 1,551 and 158 declarations; every reported endpoint uses only `propext`, `Classical.choice`, `Quot.sound` |

The measured build is the release build: `results/apple/environment.json` records the SHA-256 of
both benchmark binaries. Times depend on the machine and its load; background activity was not
controlled and load averages were not recorded.

## Linux results

The checks below were run on the released files in [`results/linux/`](results/linux/README.md).

| Check | Command | Result |
| --- | --- | --- |
| Same solutions as Apple | solution hashes in `results/linux/data/lu/accuracy.json` | our 48 non-Frank solutions have the hashes of the Apple plan, and their exact errors equal the Apple ones (48/48) |
| Medians follow from the calls | `results/linux/data/qr/HISTORICAL_CANONICAL.json` | every reported median equals the median of its 10 timed calls |
| Raw archive | `cgsolve-linux-raw.tar.gz` (attached to the [releases](https://github.com/xinjiegit/cgsolve/releases)): check every file against `MANIFEST.sha256` and join each job's `RESULT.json` to the reported calls | 45,937 files match; all 2,688 reported jobs found exactly once, with exactly their recorded call times (2026-12-18) |
| Paper numbers | `python3 experiments/linux/summarize.py` | reproduces `results/linux/summary.json` byte for byte with Python 3.9 (2026-12-18); with Python 3.12 or later, whose `sum` of floats is compensated, five geometric means differ in the last digit |
| Paper tables | `python3 tables/make_tables.py` | Linux tables match the manuscript's (2026-12-18) |
| Report | `results/linux/tools/render_unified_report.py` with the four pinned inputs (see `results/linux/README.md`) | on macOS, with the Linux-only `RLIMIT_AS` line disabled: `CASE_COMPARISON.csv` and `FINAL_RESULTS.md` byte-identical; `SUMMARY.csv` differs in the last digit of 7 floating-point values (platform math library), and `REPORT.html` accordingly (2026-12-18) |

The host was shared and loaded during the timing runs, so times at high thread counts vary more
than on the Apple M4 Pro; the paper reports this.
