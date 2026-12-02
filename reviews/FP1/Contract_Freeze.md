# Independent freeze of the FP-1 binary64 standard model

The independent reviewer approved FP-1a–FP-1d as written in
[PR #112](https://github.com/rois1995/CFD_Lean/pull/112) with no blocking items.
The approval covers the four statements and the constants `u`, `eta` and `maxFinite`,
the controls C1–C8, the `fp/` package with the staged `cfdlean` copy and the fork-pin
policy, the `fp-build` and `fp-comparator` CI jobs with their failure rule, and the
trust policy with the statements-only comparator replay and its decision rule.

| Pin | Value |
| --- | --- |
| Reviewed revision | `f4189f7c9bac3723235934942a00aed3821f778f` |
| Reviewed base | `afa398913c04022eb816566533ada8e40fc6c930` |
| Proposal SHA-256 | `94fc8b959ac78e36d144a96e05782415ac6830e47ded485f1b26ccf413562a1c` |
| FloatLib revision | `7835e85cafd3cc9af7ebfe194fa36c51f5e7a97c` |

## Binding rules

1. **Real corollaries.** The real (`ℝ`) corollary of each FP-1b, FP-1c and FP-1d claim
   is bound under the same result ID as its rational form. FP-2a cites a real corollary
   by that result ID.
2. **Downstream interface.** FP-1b, FP-1c, FP-1d and the constants are stated over core
   `Float`, `CFDLean.Exec.E1.value` and `ℚ` (with `ℝ` only through the corollaries of
   rule 1). FloatLib definitions occur only in FP-1a, which is the bridge. No FloatLib
   definition enters a trusted statement of FP-2 or FP-3.

## Implementation conditions

- The FP1d comparator configuration must be green on all six kernels, including the
  order, `abs` and `max` parts that the spike did not replay. Otherwise the
  implementation invokes the pre-approved `leanchecker-paranoid` exception with all
  five conditions linked.
- The exception's upstream report is
  [lean-dojo/FloatLib#4](https://github.com/lean-dojo/FloatLib/issues/4). The
  acceptance record links it if the exception is used.
- Every FloatLib file:line reference in the implementation documents carries the
  pinned revision `7835e85c`.
- Acceptance requires the hosted `fp-build` cold and warm times, and the
  `fp-comparator` verdict, time and peak memory of every configuration on all six
  kernels, as the proposal specifies.

Implementation proceeds under the [standing authorization](../Standing_Authorization.md)
on a new branch from `develop`. Independent implementation acceptance is a separate
decision. FP-2 needs its own freeze proposal after FP-1 is accepted.

[Reviewed proposal](../../specifications/FP1-binary64-standard-model-proposal.md) ·
[Result map](../../specifications/FP1-results.json)
