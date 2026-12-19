# Lean formalization

Lean 4 and mathlib formalization of the error analysis (Appendix `app:lean` of the paper). It
specifies the arithmetic model, defines the solver of Algorithm 1 as a rounded program, and
proves the backward- and forward-error bounds of Theorem 1 (`thm:main`). The formalization also
allows an optional orthogonal preprocessing of the rows (a Haar transform), which the implementation
does not use; Theorem 1 is the case without it (`prefixEnabled = false`). It also proves that grouping the
rotations into panels and tasks, in their original order, gives the same rounded program
(Remark `rem:blocked`). All
declarations are in the namespace `StableQRReconstruction`.

## Paper statements and their Lean theorems

| Paper | Lean |
| --- | --- |
| Arithmetic model, §2.1 | `BinaryGridWord`, `binaryRN` (`BinaryRounding.lean`), rounded operations and FMA |
| Arithmetic routines, §2.3 (`FS`, `Product`, `CMA`, `CQ`) | `fastSum`, `product`, `deferredCorrect`, `correct`, `correctedQuotient` (`ConcreteSolver.lean`); error-free identities in `ErrorFreeTransforms.lean` |
| Algorithm 1 and Remark `rem:solver-options` | `prepare`, `eliminateGate`, `terminalState`, `triangularSolve`, `generalSolution` (`ConcreteSolver.lean`) |
| Optional Haar preprocessing (not used by the implementation; not in the paper's algorithm) | `haarPrefix`, allowed only for `n ≥ 32` (`Input.prefixEnabled`, `Input.prefix_order`); depth `enabledHaarDepth` |
| Backward error, Theorem 1 (`a = 2n + 3/7`, `d = (76n − 93)/7`; with the optional Haar preprocessing both gain a term `H`) | `actual_original_backward_error_allOrder`, `actual_original_backward_error_largeOrder` (`OriginalBackward.lean`); constants `envelopeA`, `envelopeB` (`ScalarBudgets.lean`) |
| Forward error `4nuK/(1 − 4nuK)`, all `n ≥ 2` with `u ≤ 1/1024`, or `n ≥ 32` | `general_all_order_coefficient_four`, `general_coefficient_four` (`GeneralForward.lean`); `general_original_forward_*` (`OriginalBackward.lean`) |
| Corollary 1: first-order forward error `(2n + 3/7)uK + 100n²u²K²` (`2nuK` to leading order), under the hypotheses of Theorem 1 (without Haar preprocessing) and `32nuK ≤ 1` | `general_original_forward_firstOrder`, with the scalar step `firstOrder_scalar`; the simpler bound `3nuK + 100n²u²K²` is `general_original_forward_firstOrder_three` (`FirstOrder.lean`) |
| Blocked evaluation, Remark `rem:blocked` | `orderedBlockedProgram_eq`, `ordered_blocked_coefficient_four`, `ordered_blocked_all_order_coefficient_four`, `binary32_blocked_bound`, `binary64_blocked_bound` (`OrderedBlocked.lean`) |

`K` is `conditionQuantity`, the operator 2-norm of `A⁻¹` times the Frobenius norm of `A`.

## Build and check

Pinned versions: Lean `leanprover/lean4:v4.34.0-rc2` (`lean-toolchain`) and mathlib
`71a80585ee495fc24472fd0eaffc89d94e4fd8d6`; every dependency is pinned in `lake-manifest.json`.
The library is compiled with `--trust=0`, one worker, and warnings as errors (`lakefile.toml`).

```sh
cd proof
elan toolchain install leanprover/lean4:v4.34.0-rc2   # if not installed
lake exe cache get                                    # prebuilt mathlib for the pinned revision
lake build                                            # all 70 modules
```

`lake build` also compiles `Audit.lean` and `AlignmentAudit.lean`, which inventory every
declaration of the formalization (1,551 and 158 declarations), reject unsafe or partial
declarations and custom axioms, and print the axioms of each endpoint. Only `propext`,
`Classical.choice` and `Quot.sound` occur. `check.py` and `check_alignment.py` run the same
modules through the original serial checker and write receipts to a new evidence directory:

```sh
python3 check_alignment.py --mathlib .lake/packages/mathlib --evidence-dir build/alignment-check
```

A full build takes a few minutes with the mathlib cache, and single Lean processes can use
several GiB of memory.

## Scope

The model uses binary floating point with unbounded exponents. The proofs do not cover finite
exponent range (overflow, underflow), compilation of the C++ implementation, SIMD or thread
scheduling, the specialized solver for Frank-type matrices (Remark `rem:structured`), or
operation counts.
