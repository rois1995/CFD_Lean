# E1W-B Burgers restart certificate

The offline checker certifies the dx-weighted L¹ discrepancy between the
decoded binary64 trace and the exact-real first-order periodic Burgers trajectory
at the decoded initial data and recorded timesteps. It reports the exact
weighted bound, the implied per-cell bound and the weighted local defect at
every accepted prefix. The acceptance budget applies to the weighted bound.
The checker uses shared-box contraction through CFL 0.25 and requires the
local stage guards above CFL 0.25 through 0.5. It rejects a decoded timestep
above the 0.5 cap.
[Contract](../specifications/E1W-B-proposal.md) ·
[Freeze](../reviews/E1W-B/Contract_Freeze.md) ·
[Result bindings](../specifications/E1W-B-results.json)

| Result | Proof and replay |
| --- | --- |
| E1W-B-1 | [Rusanov product-box proof](../CFDLean/Schemes/Burgers/RestartContraction.lean) bounds the finite center slope on either sign interval and joins the bounds at zero. The inactive-speed proof covers the zero tilt branch. Neighbor monotonicity and conservation supply order and L¹ contraction on the product box. [Rational guard](../CFDLean/Exec/E1/RestartGuard.lean) applies E1I-B outward rounding to endpoint ranges. |
| E1W-B-2 | [Arithmetic](../CFDLean/Exec/E1/RestartArithmetic.lean) casts the rational restart map to the real kernel. [Trajectory proof](../CFDLean/Exec/E1/RestartTrajectory.lean) encloses both exact SSPRK3 stage paths and composes their contractions. Native stage words come from the E1S operation order. Whole-step rational replay incorporates final coefficient rounding in the defect. |
| E1W-B-3 | [Checker](../CFDLean/Exec/E1/RestartChecker.lean) binds trace words, checks the half-CFL cap and uses the E1P/E1S shared-box route through CFL 0.25. [Soundness](../CFDLean/Exec/E1/RestartSoundness.lean) proves prefix induction, budget validity and the reported per-cell corollary. |
| E1W-B-4 | [Compiled replay](../benchmarks/E1WBReplay.lean) checks the exact controls and frozen gate, with [independent rational comparison](../benchmarks/ReviewCases/e1w_b_compiled_replay.py) against the frozen oracle. |

A local guard rejection records its FE stage. Rechecking that stage with
radius zero diagnoses whether widening the native point by the full
unweighted L¹ radius caused the guard failure. A passing zero-radius probe
gives `radiusSensitive`. A failing center probe gives `failsAtCenter`
when the range calculations succeeded. `endpointLimit` reports a failed
range calculation. The zero-radius probe is diagnostic and leaves the
rejection in force.

A future E1W-B case-file integration would bind the offline checker to
`fv1d` runs and capture all five native SSPRK3 stage-output arrays per
step in the E1S trace order. [E1S reference](E1S.md)

## Reproduction

The replay prints each exact prefix and its native trace using `record` rows.
Each record has the case and method, the unsigned binary64 timestep word,
and all consumed output words in stage order. The negative rows record the
first attempted step. Timing covers checking and excludes record generation
and output.

```sh
lake build --wfail e1WBReplay
python3 benchmarks/ReviewCases/e1w_b_compiled_replay.py --write-words /tmp/e1w-b.words
.lake/build/bin/e1WBReplay /tmp/e1w-b.words > /tmp/e1w-b.prefixes
python3 benchmarks/ReviewCases/e1w_b_compiled_replay.py --compare /tmp/e1w-b.prefixes
```
