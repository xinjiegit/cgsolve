# Column-order study (Apple M4 Pro)

The solver sorts the columns of $A$ by increasing norm (computed approximately) unless $A$ is upper
triangular or, for $n\ge32$, has lower bandwidth at most $n/4$ (Remark `rem:solver-options` of the
paper). Among the test matrices this applies to the Gaussian, Rademacher, dense dominant and
Wilkinson families; on the dense dominant systems the sort leaves the order unchanged. This study
measures what the sort contributes, and what the baselines gain from the same column order.
Results are in [`results/apple/column_order/`](../../../results/apple/column_order/).

| File | Role |
| --- | --- |
| `natural_order.patch` | removes the sort (natural column order) from the four solver trees, including the direct reference |
| `dump_order.patch` | leaves the arithmetic unchanged and writes the selected permutation to `$CG_DUMP_ORDER` |
| `build.sh` | applies each patch to a copy of `solver/` and builds `build/column_order/{natural,dump}`; the measured sources are not modified |
| `plan.json` | the measured campaign's `plan.json` with the expected solution and factor hashes of the `natural` build (24 systems change; the others are bit-identical to the measured build) |
| `run.py` | accuracy without timing: our solver without the sort, and default Accelerate LU and QR applied to $AP$, with $P$ the solver's permutation → `accuracy.json` |
| `summarize.py` | the numbers quoted in the paper → `paper_numbers.json` |

```sh
./build.sh && experiments/apple/column_order/build.sh

# Accuracy (no timing)
python3 experiments/apple/column_order/run.py --inputs data/inputs --out results/apple/column_order/accuracy.json

# Full campaign with the solver without the sort (same protocol as the measured campaign)
export CG_PLAN=experiments/apple/column_order/plan.json
python3 experiments/apple/check_bit_identity.py --inputs data/inputs --build build/column_order/natural
python3 experiments/apple/run_campaign.py --inputs data/inputs --build build/column_order/natural --out runs/nosort-1
python3 experiments/apple/analyze.py --run runs/nosort-1 --inputs data/inputs --out runs/nosort-1/analysis --no-backward
unset CG_PLAN

python3 experiments/apple/column_order/summarize.py
```

`run.py` checks that the `dump` build returns exactly the measured build's solution and factor on
every system, and that the `natural` build returns exactly the words recorded in `plan.json`.
`summarize.py` also reports controls: the vendor QR and LU times, and our times on the band
dominant, Grcar and Frank systems (code paths unchanged), relative to the measured campaign.
