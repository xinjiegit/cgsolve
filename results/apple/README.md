# Apple M4 Pro results

Results of the measured campaign: 56 systems (48 main and 8 Frank), the accuracy protocol, and the primary
and repeat timing protocols. See [`../../experiments/apple/README.md`](../../experiments/apple/README.md)
for the protocol.

| File | Content |
| --- | --- |
| `summary.json` | per precision, over the 48 non-Frank systems: error win counts and geometric-mean error ratios vs default QR and LU; time win counts and geometric-mean time ratios vs fastest QR and default LU, per protocol |
| `comparisons.json` | per system: exact forward errors (rational squared error and its square root) of ours, default QR and default LU; per protocol, median times of ours, the fastest QR configuration (tag) and default LU, with ratios |
| `backward_errors.json` | normwise backward errors `‖b − Ax̂‖ / (‖A‖_F ‖x̂‖ + ‖b‖)` of ours and default QR, from exact integer residuals |
| `records.jsonl` | one record per job (1,512 jobs, 7,308 solver calls): times, solution hashes, exact errors, raw driver output |
| `REPORT.md` | readable summary and per-system tables |
| `environment.json` | hardware, OS, compiler, flags, threads, library versions and hashes, call counts |
| `solutions.sha256` | SHA-256 of every saved solution vector (2,520 files, about 60 MB). The vectors are `cgsolve-apple-solutions.tar.gz` (SHA-256 `bff23a279fb1364104ec7ba906631e777ed3650a2abea32cb1fba91bb91178bb`) attached to the [releases](https://github.com/xinjiegit/cgsolve/releases) of this repository. |
| `column_order/` | the same campaign with the solver without its column sort, and default LU and QR on the column-sorted systems (accuracy only); see [`../../experiments/apple/column_order/`](../../experiments/apple/column_order/README.md). Its `solutions.sha256` lists the hashes of that campaign's solution vectors, which are not archived |

All solver calls of our method returned the same solution and factor words in every repetition. Our
errors are therefore deterministic, and `check_bit_identity.py` confirms that the release build
reproduces them. Times depend on the machine and its load.
