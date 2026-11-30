# E1P weighted L¹ propagation proof map

The [frozen E1P contract](../specifications/E1P-propagation-proposal.md) and
[freeze record](../reviews/E1P/Contract_Freeze.md) cover fixed-step first-order periodic
Burgers. The [result map](../specifications/E1P-results.json) binds the four obligations.

| Claim | Proof route |
| --- | --- |
| E1P-1 | [`l1_contraction`](../CFDLean/Time/L1Contraction.lean) bounds each output difference by the output spread of pointwise max and min, then cancels the two conserved sums. |
| E1P-2 | [`eulerStep_monotoneOn` and `eulerStep_l1_contraction`](../CFDLean/Schemes/Burgers/RusanovContraction.lean) use B1 flux monotonicity for the neighbors and B3-K for the two center fluxes. Conservation gives L¹ contraction under `4A·dt ≤ dx`. |
| E1P-3 | [`propagation_bound` and `cell_error_le`](../CFDLean/Exec/E1/Propagation.lean) keep the exact iterate in the box using B1 bounds and accumulate the local budgets using the triangle inequality and contraction. Positive cell width gives the per-cell corollary. |
| E1P-4 | [`checkPropagation_sound`](../CFDLean/Exec/E1/Propagation.lean) turns accepted decoded states and word comparisons into a trace of the existing kernel. E1's `real_cell_bound` and E0's `eulerStepArray_refines` connect each local check to the mathematical step. The returned rational scan supplies every weighted prefix bound. |

Run the independent [Python oracle](../benchmarks/ReviewCases/e1p_propagation_oracle.py)
and the [native checker controls](../benchmarks/E1PropagationReplay.lean).

```sh
python3 benchmarks/ReviewCases/e1p_propagation_oracle.py
lake build --wfail e1PropagationReplay
sha256sum .lake/build/bin/e1PropagationReplay
.lake/build/bin/e1PropagationReplay
```

The three-step companion checks nine independent binary64 words and all four prefix
bounds. The 64-cell, 256-step control returns `2^-40` and prints elapsed checker time.
The negative controls check CFL, box membership, nonfinite data, state count,
cell count, successor words and a zero budget on a rounded step. The exact boundary
case accepts a zero budget. The original E1T run provides an empirical cross-check
and a mandatory CFL rejection.

Native interpretation assumes faithful compiled kernel and checker execution and
faithful recovery of binary64 words. The proof compares to the exact-real discrete
trajectory. The measured run time is empirical, and discretization error is
outside scope. The [independent implementation review](../reviews/E1P/Acceptance.md) accepted E1P-1 through E1P-4.
