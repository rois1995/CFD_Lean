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
[Result bindings](../specifications/E1W-B-results.json) ·
[Independent acceptance](../reviews/E1W-B/Acceptance.md)

| Result | Proof and replay |
| --- | --- |
| E1W-B-1 | [Rusanov product-box proof](../CFDLean/Schemes/Burgers/RestartContraction.lean) bounds the finite center slope on either sign interval and joins the bounds at zero. The inactive-speed proof covers the zero tilt branch. Neighbor monotonicity and conservation supply order and L¹ contraction on the product box. [Rational guard](../CFDLean/Exec/E1/RestartGuard.lean) applies E1I-B outward rounding to endpoint ranges. |
| E1W-B-2 | [Arithmetic](../CFDLean/Exec/E1/RestartArithmetic.lean) casts the rational restart map to the real kernel. [Trajectory proof](../CFDLean/Exec/E1/RestartTrajectory.lean) encloses both exact SSPRK3 stage paths and composes their contractions. Native stage words come from the E1S operation order. Whole-step rational replay incorporates final coefficient rounding in the defect. |
| E1W-B-3 | [Checker](../CFDLean/Exec/E1/RestartChecker.lean) binds trace words, checks the half-CFL cap and uses the E1P/E1S shared-box route through CFL 0.25. [Soundness](../CFDLean/Exec/E1/RestartSoundness.lean) proves prefix induction, budget validity and the reported per-cell corollary. |
| E1W-B-4 | [Compiled replay](../benchmarks/E1WBReplay.lean) checks the exact controls and frozen gate, with [independent rational comparison](../benchmarks/ReviewCases/e1w_b_compiled_replay.py) against the frozen oracle. |

`CheckedRun` carries a proof of its trace, so `check_sound` holds for any run the checker can return.

A local guard rejection records its FE stage. Rechecking that stage with
radius zero diagnoses whether widening the native point by the full
unweighted L¹ radius caused the guard failure. A passing zero-radius probe
gives `radiusSensitive`. A failing center probe gives `failsAtCenter`
when the range calculations succeeded. `endpointLimit` reports a failed
range calculation. The zero-radius probe is diagnostic and leaves the
rejection in force.

The compiled replay generates the stage words with Lean `Float` operations
in E1S order. The checker recomputes those words, and Python's independent
`trace` supplies reference words for comparison. The certificate binds the
compiled Lean binary64 execution.

A future E1W-B case-file integration would bind the offline checker to
`fv1d` runs and capture all five native SSPRK3 stage-output arrays per
step in the E1S trace order. [E1S reference](E1S.md)

## Hosted compiled qualification

The N = 64 sine and discontinuous square wave each met the fixed gate for
both methods at planning CFL 0.5. The weighted budget was `2^-38` and the
per-run checker limit was 60 seconds. The artifact records every prefix
bound and defect as exact rationals. The comparison checked all 4,000
accepted prefixes, the short exact traces, and the recorded binary64 words.

| Fixture | Method | Accepted prefix | Failure | Weighted bound | Per-cell bound | Checker seconds |
| --- | --- | ---: | --- | ---: | ---: | ---: |
| Sine | FE | 1000 | — | 2.163738e-14 | 1.384792e-12 | 3.397 |
| Sine | SSPRK3 | 1000 | — | 4.033133e-14 | 2.581205e-12 | 14.198 |
| Square wave | FE | 1000 | — | 5.058195e-15 | 3.237245e-13 | 3.424 |
| Square wave | SSPRK3 | 1000 | — | 1.034192e-14 | 6.618831e-13 | 14.370 |
| Over CFL cap | FE | 0 | `cfl-cap` at 1 | — | — | 0.000125 |
| Rough wave | FE | 0 | `contraction-guard` at 1 | — | — | 0.001721 |

Measured revision `f1d97ad3fb39920b32d6706681896de8c3706f8e`, Lean v4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Linux x86_64, AMD EPYC 9V74 80-Core Processor.
The executable SHA-256 is `b2505bce463a0454ccfa99d96e62f11ae0acd3dd444688b0997006dcbc7c6d4f`.
The `e1w-b-compiled-replay` artifact SHA-256 is
`abfa126a79147a8d48c52a436e9e0d557ffd979aab400dca5520e83ace16e19a`.
[Hosted run](https://github.com/rois1995/CFD_Lean/actions/runs/47545664302) ·
[Job `compiled`](https://github.com/rois1995/CFD_Lean/actions/runs/47545664302/job/145753601585) ·
[Artifact](https://github.com/rois1995/CFD_Lean/actions/runs/47545664302/artifacts/15944270228)

The reviewed head `8e6c8ffcdb3ee8190e0814a222bb443d1f0acd8c` adds only
this reference and manifest update to the measured revision. Its replay
produced the same executable SHA-256, exact prefixes, and native records.
The checker took 2.91–12.62 seconds on that runner.
[Reviewed replay](https://github.com/rois1995/CFD_Lean/actions/runs/47546821790/job/145757192217)

The theorem evidence was regenerated in Integration CI. Comparing
`evidence/raw-types.json` against the integrated develop base retained all 843
inherited type entries and added the six E1W-B bindings.
[Integration evidence job](https://github.com/rois1995/CFD_Lean/actions/runs/47543574964/job/145747137541)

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

The [proposal replay artifact](https://github.com/rois1995/CFD_Lean/actions/runs/47408833283/artifacts/15882235125)
has SHA-256 `f0f6def527519098cd1812564694ae4bab27642dad8041fddd59c6e3b0c91b89`.
[Archived workflow commands](https://github.com/rois1995/CFD_Lean/blob/d71f4cb950ea04fa178087ac6481e6473d2d7167/.github/workflows/e1w-b-proposal.yml).
