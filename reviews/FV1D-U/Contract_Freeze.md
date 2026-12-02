# Independent freeze of unified Burgers and Euler numerical options

The independent reviewer approved the FV1D-U contract in [PR #116](https://github.com/rois1995/CFD_Lean/pull/116)
with no blocking items. The verdict supplied by the owner reads:

> ACCEPT — contract freeze approved for U-L1…U-L6, U-S1…U-S4, U-B1…U-B3 and U-I, as written at d7ff84b, with
> the binding targets, hypotheses, exclusions, controls and reconstruction-variable decision record in the
> proposal. Non-blocking items 1–5 may be addressed by clarifying text in this PR before merge or recorded in the
> freeze record. None of them changes a claim.

| Pin | Value |
| --- | --- |
| Reviewed revision | `d7ff84b2575ea8b736b902f651081304f32853ce` |
| Reviewed base | `e6e3b20d9bde21fdcb004dfc1a56b45c05ddbd33` |
| Proposal SHA-256 | `d0e5b2add71ec22e7796191ef1e5611ea030419f98e568c916bd18885f9d7085` |
| Reviewed draft result map SHA-256 | `eaaa722db4bce5577fc5c41779594a86af9932b0bc8fb143b6b63ba05a848070` |
| Oracle source SHA-256 | `4d2e7d6347ec82d14ac1ca88acae63d496f291acc6334b5173fc83151f66432e` |
| Oracle stdout SHA-256 | `3df85743c038c58820c2a17943f714b6a0b5677e5b79aa617dd9002996c7104b` |

The reviewer checked the merge against `4e3ce5f1a21d9fed47c5080c9a54dad609679fb3` after #115 and allowed
synchronization after #117. Sync commit `f1530c66d56cfe07b9e20cac7832514d7b205379` merged
`1dc453ab10ed03c6d06da829a8b82ce2e324a5f9` and preserved all three reviewed files byte for byte. The current
result map adds freeze metadata to the reviewed draft.

The U-L and U-S targets are in `CFDLean.Exec.FV1D`. The U-B targets are in `CFDLean.Exec`.

| Claim | Binding targets |
| --- | --- |
| U-L1 | `eulerMusclCell_refines`, for `eulerMusclCell` and `realEulerMusclPair` |
| U-L2 | `eulerMusclStep_refines`, for `eulerMusclStep` and `realEulerMusclReconstruction` |
| U-L3 | `eulerMusclCell_minmod`, `eulerMusclStep_minmod` |
| U-L4 | `eulerMusclCell_admissible`, for `eulerMusclCell` and `selectEulerPair` |
| U-L5 | `eulerMusclCell_constant`, `eulerMusclStep_constant` |
| U-L6 | `eulerMusclStep_weightedTotals`, for `eulerMusclStep` |
| U-S1 | `eulerSsprk2Step_refines`, `eulerSsprk3Step_refines` |
| U-S2 | `eulerSsprk2Stages_weightedTotals`, `eulerSsprk3Stages_weightedTotals` |
| U-S3 | `eulerSsprk2Stages_constant`, `eulerSsprk3Stages_constant` |
| U-S4 | `eulerSsprk2Stage_tracesAdmissible`, `eulerSsprk3Stage_tracesAdmissible` |
| U-B1 | `burgersNonuniformSsprk2_refines`, `burgersNonuniformSsprk3_refines`, `burgersWenoSsprk2_refines` |
| U-B2 | `burgersNonuniformSsprk2Stages_weightedTotal`, `burgersNonuniformSsprk3Stages_weightedTotal`, `burgersWenoSsprk2Stages_weightedTotal` |
| U-B3 | `burgersNonuniformSsprk2Stages_constant`, `burgersNonuniformSsprk3Stages_constant`, `burgersWenoSsprk2Stages_constant` |
| U-I | `CFDLean.Exec.FV1D.burgersStep_dispatch` and `CFDLean.Exec.FV1D.eulerStep_dispatch`, for `burgersStep` and `eulerStep` |

The smooth sweep and fallback stress case are oracle-level cross-checks with prescribed dissipation speed.
The implementation PR will document that scope. The reviewer also recommended a native or ReviewCases control
combining nonzero MUSCL slopes with physical sound speed, with numerical enclosures or a tolerance if needed,
and noted that the Euler WENO SSP control uses a constant field.

The driver must check Euler admissibility after every stage and fail closed on invalid states before relying on
U-S1 or passing the state to another FE evaluation. U-S4 also uses admissibility of the current FE input.
Updated-mean positivity remains outside the exact-real claims. The replicated-width Euler minmod route uses E-F
alone. The CLI spellings `vanleer` and `vanalbada` map to Lean constructors `.vanLeer` and `.vanAlbada`.

[Reviewed proposal](../../specifications/FV1D-unified-proposal.md) ·
[Rational oracle](../../benchmarks/ReviewCases/fv1d_unified_oracle.py)
