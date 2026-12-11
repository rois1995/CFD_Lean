# C3 · Use the shared Rusanov transfer for the historical 1D interface

Route the historical `FV1D.face` through the common cell-centred numerical transfer. The legacy callers use one unit face and retain their supplied model arithmetic. The compatibility theorem proves that the central contribution is still scaled by the supplied half and that the same half scales the maximum speed before multiplying the state jump. The theorem preserves that operation order for every scalar and state type.

## Principles compliance

Apply principles 2, 7 through 12, 14 and 18. Keep the existing shared Rusanov definition and transport the old refinement proofs through the component equation. The compatibility name remains for the old refinements until their catalogue and archived comparisons have qualified.

## Replay and acceptance

Verify the installed Lean modules, the full proof audit, native U2 and Burgers replays, and the archived Euler executable-closure digest. The source verifier checks the exact new modules before resolving earlier pinned source. Recheck the rejected paths and the arithmetic profile used by each live driver.

## Uniform array step

Use the shared periodic gather to assemble the transferred residual in the historical uniform array step. Retain the supplied model operations and the same divide-before-scale update. Prove agreement with the old modulo-index expression for every state type, including singleton and empty storage. The existing real refinements use that equation, and native replay checks the binary64 observations.

## Uniform, graded and reconstructed arrays

Use one periodic residual update across all three representations. A
uniform width is a constant field. A graded width is read at the cell.
Reconstruction computes its selected face traces before the common residual
and update. The common gather stores each oriented transfer once per stage.
The component identities retain the original arithmetic
expressions, including the wraparound face and the order of subtraction.

Periodic SSPRK2 and SSPRK3 apply the same Forward Euler update through
the shared autonomous tableau. For graded meshes the stage widths stay
fixed, while the traces and transfers are recomputed from that stage's
state. The compatibility statements preserve each existing coefficient
and the order of the blends, including all three uniform Burgers dispatches.
The paired compiled replay at the pinned `5fbc1b3` archive compares stage
input words, maximum speeds and owners, and final output words for Burgers
and Euler on both grid types, with eight reconstruction choices and all
three integrators. Retiring the public historical entry points
still requires the frozen statement and replay dispositions.
