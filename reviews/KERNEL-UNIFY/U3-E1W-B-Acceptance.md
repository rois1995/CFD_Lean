# U3 E1W-B restart checker binding implementation acceptance

The independent freeze approved `d7901083c08f0b7635e402ade1071e63943b91af`.
The independent implementation review approved
`7eba67d9fe05808e658015e723bf12ebd9d0ad5a` with no blocking items.
Integration CI, Documentation CI, FP build and the compiled qualification
passed on that head. GitHub merged it into `develop` at
`699ff97a9b0c78590e3338d859b8fc9e3685ccb5`.
[Freeze review](https://github.com/rois1995/CFD_Lean/pull/187#issuecomment-7489648500) ·
[Implementation review](https://github.com/rois1995/CFD_Lean/pull/188#issuecomment-7492283916) ·
[Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/47887300232) ·
[Documentation CI](https://github.com/rois1995/CFD_Lean/actions/runs/47887300228) ·
[FP build](https://github.com/rois1995/CFD_Lean/actions/runs/47887300223)

## Bound theorems and source integrity

The result map binds `sharedNativeStages_eq`, `sharedRatStep_eq`,
`checkShared_eq` and `checkShared_sound`. The two checkers use one worker
with a proof-carrying selection of the native stages, rational FE and
rational step. `sharedRatEuler_eq` carries the two FE defects in
`sspContractWith`. `sharedRatStep_eq` carries the final rational defect in
`scanWith`. `sharedNativeStages_eq` preserves the ordered stage words
checked in `certifyStepWith`. Native and rational stages use the pure
tableau and the existing indexed FE. The worker preserves the full
dependent checker result, including the first rejection, and the original
dx-weighted L¹ prefix and per-cell bounds.
[Result map](../../specifications/KERNEL-UNIFY-U3-E1W-B-results.json)

The verifier checks the frozen checker sections and the public signatures
of `sspContract`, `methodContract`, `certifyStep`, `scan` and `check`.
It also checks their exact raw types and those of `ValidStep`,
`CheckedTrace`, `CheckedRun` and `check_sound` against the proposal base.
The ledger pins source `79adef8f713624edaa36a609fd4c1fa7921cc470`, 94
dependency digests and the supporting rational FE theorem.
[Binding ledger](../../specifications/KERNEL-UNIFY-U3-E1W-B-bindings.json)

## Compiled qualification

The run on the approved head reproduced both executable digests, all
4,000 exact qualification prefixes, every native stage word and the
short and mixed traces. The rough and over-cap cases rejected at prefix
1. The stage-local control rejected at the second FE stage. The frozen
oracle reproduced the recorded words and exact rational error
prefixes.
[Archived source-candidate evidence](../../evidence/E1/u3-shared-restart-burgers-native-replay.json) ·
[Approved-head compiled run](https://github.com/rois1995/CFD_Lean/actions/runs/47887300219/job/146867732609)

Paired checker timings from the approved run on the same GitHub-hosted
Linux x86_64 runner, image `ubuntu26` version `20261129.15.1`.
Every accepted row completed 1,000 steps on 64 cells within the original
strict 60-second gate.

| Case | Legacy (s) | Shared (s) | Shared / legacy |
| --- | ---: | ---: | ---: |
| sine-fe | 4.321 | 4.045 | 0.94× |
| sine-ssprk3 | 18.222 | 16.068 | 0.88× |
| square-fe | 4.337 | 3.889 | 0.90× |
| square-ssprk3 | 18.538 | 16.460 | 0.89× |

## Follow-up

Carry the common autonomous SSPRK3 slot readout and common indexed compile
lemma into U4, alongside the implemented-versus-paper record. Include the
E1W-B timings in the U4 cost comparison with E1E. The measurements cover
different numerical workloads and leave the cause of the E1E slowdown open.
The exported ℚ instance lemma for `eulerStepArray_eqGeneric` remains open.
The proof-carrying kernel selection is a candidate for the U5 certificate
engine design.
[E1E acceptance and timing comparison](U3-E1E-Acceptance.md) ·
[Plan](../../specifications/KERNEL-UNIFY-proposal.md#u3-pin-amendments)
