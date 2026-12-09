# U4 SSPRK3 and indexed Forward Euler helper acceptance

The independent scope review froze
`bb74d1c1878920c87e2f2622519b68ba346ff575`. The independent implementation
review approved `32d9d500c99799779bdda2ac1c213f6cfe51c77e` with no blocking
items. Integration, Documentation and the E1W-B compiled check passed.
GitHub merged the approved head into `develop` at
`a4d9f31dfe2f768e917138fddc8eb570189975ae`.
[Scope review](https://github.com/rois1995/CFD_Lean/pull/192#issuecomment-7496474042) ·
[Acceptance review](https://github.com/rois1995/CFD_Lean/pull/193#issuecomment-7498930599) ·
[Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/47935957689) ·
[E1W-B compiled CI](https://github.com/rois1995/CFD_Lean/actions/runs/47935957065)

The review accepted `ssprk3Slots_eq` for the five ordered pure observations,
`advanceIndexedArray_eq` for indexed periodic FE readout and
`eulerStepArray_rat_eqGeneric` for the exact rational specialization. The
existing producer statements, three compiler substitution statements and
effectful checker paths were preserved. The verifier checks the six scoped
live successor sets and still verifies the original U3 ledgers.
[Helper freeze](../../specifications/KERNEL-UNIFY-U4-helpers-pin-proposal.md) ·
[Successor ledger](../../specifications/KERNEL-UNIFY-U4-helpers-bindings.json)

The pinned implementation tree reproduced the E1S, E1M, E1I-B, E1I-M, E1E
and E1W-B observations and rejection controls. The four E1W-B positive cases
reached 1,000 steps. The longest shared checker took 12.18 seconds against
the 60-second qualification limit.
[Integration replay reports](https://github.com/rois1995/CFD_Lean/actions/runs/47922314780) ·
[E1W-B replay](../../evidence/E1/u4-helpers-e1w-b-native-replay.json)

## E1E timing follow-up

The [replay source](../../benchmarks/E1SharedEulerIntervalReplay.lean) calls
`checkEuler` first and `checkSharedEuler` second in `compareTimed` on the same
parameters, initial state and observed steps. The two `checker_ns` entries
time those full calls in that order. The table uses these within-executable
pairs. The separately compiled legacy replay reports its own single time.

| Method | Cells × steps | U3 legacy / shared (s) | U3 shared/legacy | U4 legacy / shared (s) | U4 shared/legacy |
| --- | --- | ---: | ---: | ---: | ---: |
| FE | 16 × 8 | 0.26 / 0.41 | 1.57× | 0.33 / 0.29 | 0.90× |
| FE | 64 × 16 | 2.27 / 3.35 | 1.47× | 2.70 / 2.49 | 0.92× |
| FE | 16 × 24 | 0.66 / 0.98 | 1.48× | 0.82 / 0.74 | 0.90× |
| SSPRK3 | 16 × 8 | 1.07 / 5.35 | 5.01× | 1.36 / 2.09 | 1.54× |
| SSPRK3 | 64 × 16 | 9.17 / 43.36 | 4.73× | 11.13 / 17.20 | 1.55× |
| SSPRK3 | 16 × 24 | 1.50 / 7.44 | 4.98× | 1.87 / 2.98 | 1.59× |

The U4 SSPRK3 rows still exceed the 1.2× follow-up target. The archives
report the same runner image and version in separate jobs. Attributing the
change to a compiler substitution requires reproducing both source
revisions on one runner, check whether the effectful stage call reaches the
indexed `@[csimp]` target, and time the Float schedule, audited `Eval 80`
stages and full checker separately. Record whether the same inputs reproduce
the slowdown in the evaluator.
[U3 E1E report](../../evidence/E1/u3-shared-euler-interval-native-replay.json) ·
[U4 E1E report](../../evidence/E1/u4-helpers-e1e-native-replay.json) ·
[U4 measurement gate](../../specifications/KERNEL-UNIFY-U4-proposal.md#acceptance-checks)
