# Linux results (AMD EPYC 9354)

Results of the Linux experiments of appendix `app:linux`: the QR-timing study on the 48 non-Frank
test systems and the default-baseline study (accuracy against AOCL QR and LU, and default LU timing)
on all 56 systems. The protocol is described in
[`../../experiments/linux/README.md`](../../experiments/linux/README.md).

| File | Content |
| --- | --- |
| `summary.json` | numbers quoted in the paper (`app:linux`, §5), written by [`../../experiments/linux/summarize.py`](../../experiments/linux/summarize.py) |
| `data/lu/accuracy.json` | default-baseline study, one row per system and method: exact forward error (reduced rational squared error and its square root), validity and solution hash. Methods: `ours_selected_stored` (our solver, 48 systems), `aocl_qr`, `aocl_lu` and `mkl_qr` (vendor defaults, 56 systems), `structural` and `plain` (specialized Frank solver with and without compensation, 8 Frank systems) |
| `data/lu/timing.json` | default-baseline study, one row per system, method and session: median and individual times in seconds of our solver (`csg`), AOCL default LU (`aocl_lu`) and the specialized Frank solver (`structural`) |
| `data/qr/HISTORICAL_CANONICAL.json` | QR-timing study: every configuration (library, SHA-256, threads, CPUs), and for every system, configuration, session and timing boundary the ten timed calls, their median and the errors |
| `canonical_report/` | reduction of the QR-timing study and the LU data: `CASE_COMPARISON.csv` (one row per paired comparison of our solver with each QR backend and with LU), `SUMMARY.csv` (aggregates), `FINAL_RESULTS.md` and `REPORT.html` (readable report), `REPORT_RECEIPT.json` (input and output hashes) |
| `provenance/CAMPAIGN_CONTEXT.json` | execution order of the phases, host load during each phase, and source and build identities |
| `tools/render_unified_report.py` | produces `canonical_report/` from the three data files and the campaign context |

Times in `CASE_COMPARISON.csv` and `SUMMARY.csv` are in milliseconds. Ratios are ours divided by the
baseline, so values below 1 favor our solver. A failed solve has no error value and is never counted
as a win or a loss. The paper uses the reusable-workspace boundary and the configuration of our
solver labelled `QR-selected general CSG`; the rows labelled `CSG reference policy` (a second set of
builds of our solver) and the lifecycle boundary (workspace created and destroyed in every call) are
not used in the paper.

The raw per-call records are not in this repository: they are `cgsolve-linux-raw.tar.gz` (531 MB,
SHA-256 `f8bf4ff62f5207999d7755b8b8026b78f5f4102e962fab5fc2957cae9bb5832b`) attached to the [releases](https://github.com/xinjiegit/cgsolve/releases) of this repository. Its
`MANIFEST.sha256` lists every file; each of the 2,688 timed QR jobs of
`data/qr/HISTORICAL_CANONICAL.json` appears in it exactly once, with exactly the recorded call times.

## Reproducing the paper's numbers and the report

```sh
python3 experiments/linux/summarize.py      # results/linux/summary.json
python3 tables/make_tables.py               # Linux tables in tables/generated/
python3 results/linux/tools/render_unified_report.py \
  --qr-analysis results/linux/data/qr/HISTORICAL_CANONICAL.json \
  --qr-sha256 368a9d0ca9e5d79b28461dc9d27e287a31d7e7e0f41b178f892817b2cc346aab \
  --lu-root results/linux/data/lu \
  --accuracy-sha256 4f6219898955d47f4d96f67ece405f8e8a60123e6e1e54d81d9354ba1a013b59 \
  --timing-sha256 2dc78e8338a6589ed6ce951af16cfe1d51e9ebfdabca072ea21545c299f82a76 \
  --campaign-context results/linux/provenance/CAMPAIGN_CONTEXT.json \
  --campaign-context-sha256 c105b725e0f0dcee6a682c9c9f1c613ba1d777cc502972809a9a5f8889cbb1e8 \
  --output /path/to/new/directory
```

The renderer needs only the Python standard library and runs on Linux; on other systems, remove its
`RLIMIT_AS` limit. On Linux it reproduces `canonical_report/` byte for byte; on macOS, the last digit of
seven floating-point values in `SUMMARY.csv` differs because of the platform's math library.
