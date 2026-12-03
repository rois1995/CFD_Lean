# Independent FV1D-U implementation acceptance

The independent reviewer found no blocking items in [PR #125](https://github.com/rois1995/CFD_Lean/pull/125).

> ACCEPT — U1L-2 implementation of U-S1…U-S4 and U-I is accepted at 1ea778cf, subject to green hosted Integration CI,
> Documentation CI and the comparator on that head. Together with U1L-1, this completes the FV1D-U implementation of all
> fourteen frozen claims.

| Review input | Revision |
| --- | --- |
| [U1L-1 implementation](https://github.com/rois1995/CFD_Lean/pull/120) | `f530dad5b34964e0dc021f8803da2e59490a8d86` |
| [U1L-2 implementation](https://github.com/rois1995/CFD_Lean/pull/125) | `1ea778cf1c032f6fd29352cb6f1d9cb2a3f5d1cc` |
| U1L-2 develop base | `6ad8012136bbf298534bcc999c88f8c9fe0b0d04` |
| Reviewed [original proposal](../../specifications/FV1D-unified-proposal.md) | `d7ff84b2575ea8b736b902f651081304f32853ce` |
| [Original freeze record](Contract_Freeze.md) | `79977bfa747c9d91d134db73947ccc2bd1ee1de9` |
| Reviewed [U-L3 amendment](../../specifications/FV1D-unified-amendment-1.md) | `1b37aef4f5c910229b61c3df75801369e9686869` |
| [Amendment freeze record](Amendment-1_Freeze.md) | `4fc36f37f653a914206f5f2147e2b52380a84bd6` |
| [U1L-1 acceptance record](U1L-1_Acceptance.md) | `68f8ef7453d646105546a320ea01b188205b703c` |

Hosted Integration CI, Documentation CI and the paranoid comparator passed on both reviewed heads.

- U1L-1 · [Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/46894866063) · [Documentation CI](https://github.com/rois1995/CFD_Lean/actions/runs/46894866049) · [Paranoid comparator](https://github.com/rois1995/CFD_Lean/actions/runs/46894850337)
- U1L-2 · [Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/47066207267) · [Documentation CI](https://github.com/rois1995/CFD_Lean/actions/runs/47066207245) · [Paranoid comparator](https://github.com/rois1995/CFD_Lean/actions/runs/47066197833)

## Accepted bindings

| Claim | Accepted declarations |
| --- | --- |
| U-L1 | `CFDLean.Exec.FV1D.eulerMusclCell_refines` |
| U-L2 | `CFDLean.Exec.FV1D.eulerMusclStep_refines` |
| U-L3 | `CFDLean.Exec.FV1D.eulerMusclCell_minmod`, `CFDLean.Exec.FV1D.eulerMusclStep_minmod` |
| U-L4 | `CFDLean.Exec.FV1D.eulerMusclCell_admissible` |
| U-L5 | `CFDLean.Exec.FV1D.eulerMusclCell_constant`, `CFDLean.Exec.FV1D.eulerMusclStep_constant` |
| U-L6 | `CFDLean.Exec.FV1D.eulerMusclStep_weightedTotals` |
| U-S1 | `CFDLean.Exec.FV1D.eulerSsprk2Step_refines`, `CFDLean.Exec.FV1D.eulerSsprk3Step_refines` |
| U-S2 | `CFDLean.Exec.FV1D.eulerSsprk2Stages_weightedTotals`, `CFDLean.Exec.FV1D.eulerSsprk3Stages_weightedTotals` |
| U-S3 | `CFDLean.Exec.FV1D.eulerSsprk2Stages_constant`, `CFDLean.Exec.FV1D.eulerSsprk3Stages_constant` |
| U-S4 | `CFDLean.Exec.FV1D.eulerSsprk2Stage_tracesAdmissible`, `CFDLean.Exec.FV1D.eulerSsprk3Stage_tracesAdmissible` |
| U-B1 | `CFDLean.Exec.burgersNonuniformSsprk2_refines`, `CFDLean.Exec.burgersNonuniformSsprk3_refines`, `CFDLean.Exec.burgersWenoSsprk2_refines` |
| U-B2 | `CFDLean.Exec.burgersNonuniformSsprk2Stages_weightedTotal`, `CFDLean.Exec.burgersNonuniformSsprk3Stages_weightedTotal`, `CFDLean.Exec.burgersWenoSsprk2Stages_weightedTotal` |
| U-B3 | `CFDLean.Exec.burgersNonuniformSsprk2Stages_constant`, `CFDLean.Exec.burgersNonuniformSsprk3Stages_constant`, `CFDLean.Exec.burgersWenoSsprk2Stages_constant` |
| U-I | `CFDLean.Exec.FV1D.burgersStep_dispatch`, `CFDLean.Exec.FV1D.eulerStep_dispatch` |

The [result map](../../specifications/FV1D-unified-results.json) and [proof map](../../references/FV1D-unified.md)
record the reviewed controls. The comparator covers U-L2, all three U-B1 refinements and both U-S1 refinements.
The verifier and kernel inventory cover all 27 bindings. The rational replay passed, and the two native Euler
controls had maximum absolute errors of `1.117e-16` (van Leer SSPRK3) and `9.077e-17` (WENO SSPRK2), both within
`2e-13`. The [reviewed raw-type pin](../../evidence/raw-types.json) has SHA-256
`a42332a13d9d9ae1964658f03164de9034da5ad1be4f8014de499944d231b51d`.

## Non-blocking review notes

1. U1L-1 added the public alias `eulerFace_real` for the existing Euler face equality. U1L-2 added
   `eulerMusclStep_real_eq`, `realEulerMusclPair_constant` and `eulerWeightedTotals_eq_ofFn` to
   [UnifiedMUSCLRefinement.lean](../../CFDLean/Exec/UnifiedMUSCLRefinement.lean). These aliases expose
   existing equalities. The U1L-1 bindings and their types are unchanged.
2. U-S4 is stated for `eulerSelectedPair`. The minmod and WENO routes consume that selection directly,
   the other limiter routes use the selection through `eulerMusclStep_eq_reconstructedStep`, and the first-order
   route uses the adjacent means. The reviewer made a separate reconstruction-link lemma optional.
3. The executable minmod route uses `ε = 0` and the real target uses `ε = 1`. Minmod ignores `ε`
   definitionally, so both calls use the same reconstruction.
4. The Decimal WENO reference shares the frozen oracle's `weno_edge` endpoint fitter and evaluates the
   physical-speed comparison independently of Lean. The comparisons are empirical binary64 controls.

PR-U1a introduces the unified driver interface. PR-U1b follows it and enables the Euler SSPRK2/3 and
non-minmod limiter combinations, the U-B1 Burgers routes, and shared dispatch through `burgersStep`
and `eulerStep`.
