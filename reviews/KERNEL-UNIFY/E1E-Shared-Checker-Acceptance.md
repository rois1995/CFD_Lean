# E1E shared checker acceptance

The [independent freeze](https://github.com/rois1995/CFD_Lean/pull/218#issuecomment-7545075694)
approved `2ec633eb2e17bd0ff5dd0728dc6eaaecbbef284b`. The cost
qualification is recorded in the [materialization acceptance](E1E-Stage-Materialization-Acceptance.md).
The [independent rebind review](https://github.com/rois1995/CFD_Lean/pull/221#issuecomment-7551781112)
approved `7312b19899f0598b3ef9886f570b871cd79e57c3`, merged as
`4c06d9d5a67d627bafed3ae9a50b826cf1815089`.

| Acceptance check | Evidence |
| --- | --- |
| Complete checker equality | `sharedEulerStep_compiled` proves that the stored schedule preserves the shared step. `checkSharedEuler_eq` equates the complete result, including the first rejection prefix. `checkSharedEuler_sound` remains bound to U3-E1E-B. |
| Accepted controls | [Integration 48299785208](https://github.com/rois1995/CFD_Lean/actions/runs/48299785208) ran the oracle, fixtures and compiled driver cases. The [native replay artifact](https://github.com/rois1995/CFD_Lean/actions/runs/48299785208/artifacts/16284093041) has digest `sha256:a2dbb6a5a9c71e031aaa1908a1d8599a1aa9c5a2a1309faec3a00760d4254053`. |
| Same-runner performance | [Certificate replay 48299785247](https://github.com/rois1995/CFD_Lean/actions/runs/48299785247) measured 0.882–0.906× for FE and 0.694–0.711× for SSPRK3. All six rows passed 1.2×. The [cost artifact](https://github.com/rois1995/CFD_Lean/actions/runs/48299785247/artifacts/16284445294) has digest `sha256:6b3187f50dfda49c1d970fb810d637fefada8fb789b7b0bcb7b524e39764e460`. |
| Production binding | [PR #221](https://github.com/rois1995/CFD_Lean/pull/221) changed the single E1E call in `FVMain.lean`. The review confirmed the scope and capacity guards, trace and serialization and the exact source pin. [Documentation CI](https://github.com/rois1995/CFD_Lean/actions/runs/48299785238) passed on the same head. |

`checkEuler` remains in `EulerIntervalTrajectory.lean` for its definition
and proofs and in `E1EulerIntervalReplay`, `E1SharedEulerIntervalReplay`
and `U4EulerCost` as a reference. The production driver uses
`checkSharedEuler`. The archived study and rebind runs above identify
the replay and source revisions.
