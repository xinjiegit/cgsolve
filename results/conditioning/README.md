# Conditioning results

See [`../../experiments/conditioning/METHOD.md`](../../experiments/conditioning/METHOD.md).

| File | Content |
| --- | --- |
| `analytic_bounds.json` | exact rational upper bounds on K, 4nuK and 4nuK/(1−4nuK) for dense dominant, band dominant and Wilkinson (24 systems) |
| `certified.json` | outward-rounded lower bounds on K (all non-Frank families), the Grcar upper bound, inverse power iteration estimates, and the analytic Frank bracket (28 distinct matrices) |
| `svd.json` | κ₂ from full SVDs (24 matrices) and the analytic Frank lower bound |
| `figure_data56.json` | per system: observed error, premise status (`certified`, `excluded`, `unproved`), K estimate and bounds; input to the comparison with the error bound in `sec:accuracy` (the figure was removed from the paper) |

The premise holds for 30 systems, fails for 18, and is undetermined for 8.
