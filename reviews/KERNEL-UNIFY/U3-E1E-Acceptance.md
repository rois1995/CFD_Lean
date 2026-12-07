# U3 E1E audited Euler interval binding implementation acceptance

The independent freeze approved the E1E amendment at
`f899393c7980a20c2ea88187817f468a1ca2c56a`. The independent implementation
review approved `4ab4629714b832fe3f39cbb49ad2abc9afa6e7aa` without blocking
items. Integration CI, Documentation CI and the FP build passed on that
head. GitHub merged it into `develop` at
`eafbf5a29cecd550121389ab24468bc3cead6d97`.
[Freeze review](https://github.com/rois1995/CFD_Lean/pull/184#issuecomment-7469311998) ·
[Implementation review](https://github.com/rois1995/CFD_Lean/pull/185#issuecomment-7470490494) ·
[Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/47737363443) ·
[Documentation CI](https://github.com/rois1995/CFD_Lean/actions/runs/47737363295) ·
[FP build](https://github.com/rois1995/CFD_Lean/actions/runs/47737363402)

## Bound theorems and source integrity

The result map binds `sharedAuditedEulerStep_eq`, `sharedEulerStage_admissible`,
`sharedAuditedEulerStep_fits` and `checkSharedEuler_sound` in
`CFDLean.Exec.E1.Interval`. The `sharedEulerFE_eq` and `sharedEulerStep_eq`
witnesses use the existing generic Euler equalities. The compiled FE uses
`@[csimp] sharedEulerFE_compiled` and the indexed `.fv1d` profile with the
conserved three-component lift. The `sharedEulerStage_eq` witness preserves
the complete audited result. The SSPRK3 proof uses
`FV.ssprk3Tableau_autonomousM` with `storeEuler` around every FE output and
both blends. The `sharedEulerAdapter_eq`, `sharedEulerExact_eq` and
`checkSharedEuler_eq` witnesses preserve the decoded parameters, stage
admissibility and arithmetic bounds at every accepted prefix.
[Result map](../../specifications/KERNEL-UNIFY-U3-E1E-results.json)

The verifier's `check_u3_e1e_base_sources` checks the frozen source digests.
It compares the original module contents after accounting for the approved
Euler compatibility import and the additions before each namespace close.
The additions follow `auditedEulerStep_fits` in `EulerInterval.lean` and
`eulerScopeReason_none_iff` in `EulerIntervalTrajectory.lean`. The ledger pins
the replacement source `2ba9626dc0644f55b56d385ec22531b5004bc36e` and 81
dependency digests.
[Binding ledger](../../specifications/KERNEL-UNIFY-U3-E1E-bindings.json)

## Replay and checker cost

Integration CI on the approved head reproduced all three executable digests,
the five short traces, the six validation rejections, the six qualification
outcomes and the complete case-only driver observations. The driver had six
accepted cases, five rejections and four scope exclusions. The legacy E1,
E1S and E1I-M certificate payload comparison passed.
[Source-candidate replay archive](../../evidence/E1/u3-shared-euler-interval-native-replay.json) ·
[Approved-head Integration job](https://github.com/rois1995/CFD_Lean/actions/runs/47737363443/job/146360430211)

The following paired checker timings are from the approved-head run on the same
GitHub-hosted Linux x86_64 runner, image `ubuntu26` version `20261129.15.1`.

| Method | Cells | Steps | Outcome | Legacy (s) | Shared (s) | Shared / legacy |
| --- | ---: | ---: | --- | ---: | ---: | ---: |
| FE | 16 | 8 | Accepted | 0.257 | 0.376 | 1.46× |
| FE | 64 | 16 | Accepted | 2.091 | 3.149 | 1.51× |
| FE | 16 | 24 | Width budget at prefix 19 | 0.627 | 0.930 | 1.48× |
| SSPRK3 | 16 | 8 | Accepted | 1.065 | 5.351 | 5.02× |
| SSPRK3 | 64 | 16 | Accepted | 8.697 | 43.290 | 4.98× |
| SSPRK3 | 16 | 24 | Width budget at prefix 11 | 1.469 | 7.535 | 5.13× |

The shared checker took longer in all six rows on both runs. These are elapsed
times for the recorded fixtures. They leave the source of the overhead open.
Track the cost in U4 and profile it before any production switch, starting with
stage history in the effectful tableau and component evaluation across the
indexed transfer and storage. The production `fv1d` case path uses
`checkEuler`.

The next U3 amendment is the Burgers E1W-B binding. U4 also carries the
implemented-versus-paper record, common autonomous SSPRK3 abbreviation and
common indexed compiler lemma. The exported ℚ instance lemma for
`eulerStepArray_eqGeneric` remains open.
[U3 plan](../../specifications/KERNEL-UNIFY-proposal.md#u3-pin-amendments)
