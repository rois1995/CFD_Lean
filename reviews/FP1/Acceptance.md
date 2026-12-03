# Independent FP-1 implementation acceptance

The independent reviewer accepted the implementation of FP-1a through FP-1d in
[PR #126](https://github.com/rois1995/CFD_Lean/pull/126). The acceptance follows one review round with conditions:
- condition 1: the release-verification comparator gating, fixed in `ba3bdea`;
- condition 2: the cold build, axiom audit and paranoid comparator could not be rerun in the reviewer's environment,
  and the author chose to accept the hosted runs as that evidence.
The develop reconciliation (`8d74407`) changes no FP-1 source, pin, challenge, comparator configuration or result
binding.

| Review input | Revision |
| --- | --- |
| First reviewed implementation | `e50b1149c943abaff75e9e02df7a8289b4ed231b` |
| Accepted implementation head | `2047d6187a57435c1d03a08bffa5c710031910a7` |
| Contract freeze | [Contract_Freeze.md](Contract_Freeze.md), reviewed revision `f4189f7c9bac3723235934942a00aed3821f778f` |
| Proposal SHA-256 | `94fc8b959ac78e36d144a96e05782415ac6830e47ded485f1b26ccf413562a1c` (unchanged) |
| FloatLib revision | `7835e85cafd3cc9af7ebfe194fa36c51f5e7a97c` (not moved) |
| Lean / Mathlib | `v4.36.0` / `fc4f59e5…`, shared with the root package |

| Result | Accepted bindings |
| --- | --- |
| FP-1a | `CFDLeanFP.Binary64.value_toReal_ofFloat` |
| FP-1b | `add_error`, `sub_error`, `mul_error`, `div_error` and their `_real` corollaries |
| FP-1c | `add_isFinite`, `sub_isFinite`, `mul_isFinite`, `div_isFinite` and their `_real` corollaries |
| FP-1d | `value_neg`, `value_abs`, `le_iff`, `value_max`, `value_two` and their `_real` corollaries |
| Controls | C1–C8 and the C3–C5 theorem instances |

All names are in namespace `CFDLeanFP.Binary64`. The statements match the frozen proposal exactly. Every claim has a
real corollary under the same ID (binding rule 1). FloatLib definitions occur only in FP-1a (binding rule 2). `−` is
proved through `float_sub_eq_add_neg` and composes no FloatLib subtraction lemma. FP-1a goes through `value_eq_match`,
with no change to `CFDLean/Exec/E1`. `u`, `eta` and `maxFinite` are hand-reviewed trusted definitions, hashed in
`evidence/SHA256SUMS`. The paranoid-replay exception for `leanchecker-paranoid` was not invoked: all six kernels
accept every configuration.
[Proof map](../../references/FP1-binary64-standard-model.md) · [Result map](../../specifications/FP1-results.json)

## Hosted evidence

- [FP verification on the accepted head](https://github.com/rois1995/CFD_Lean/actions/runs/47098166308): fp-build
  plus 11 `fp-comparator` configurations, Lean's default kernel and five external kernels, all accepting. The axiom
  audit covers 113 declarations, within `propext`, `Classical.choice` and `Quot.sound`; the binding check covers 38
  declarations in 11 configurations. Per-kernel verdict, time and peak memory: PR #126 comment "Hosted evidence for
  condition 2" and the run artifacts.
- [Cold fp-build](https://github.com/rois1995/CFD_Lean/actions/runs/47069749243): 315 s with FloatLib built from
  source, on the earlier commit `84b242b` with the same pins and FP-1a–FP-1d sources. Since then only the C3 operand
  lemma `c3_half` and the C3 instance changed (`1 / 2` written as `2 ^ (-1)`), in `Controls.lean` and the challenge.
- [Integration CI on the accepted head](https://github.com/rois1995/CFD_Lean/actions/runs/47098166494).

The release path of the FP workflow (`release: true`) is first exercised by the next release PR, which must show all
11 comparator jobs.
