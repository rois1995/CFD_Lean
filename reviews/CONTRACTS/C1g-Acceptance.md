# C1g independent implementation acceptance

Claude Opus 5.5 at medium effort approved the geometry batch at the integrated
`develop` revision `0b8ced26d7dff5ee8cbcd71352fd8c21096629ba`. The reviewer
inspected the [frozen scope](../../specifications/CONTRACTS-C1g-proposal.md),
the [result bindings](../../specifications/CONTRACTS-C1g-results.json) and the
Lean implementation, and independently recomputed the rational controls.
Hosted Integration CI provides the build and audit evidence.

| PR | Integrated revision | Matching tree | Integration CI |
| --- | --- | --- | --- |
| [#239](https://github.com/rois1995/CFD_Lean/pull/239) | `975f88f9a72f65dbba18e379aeca20bcb6a514e9` | `aa8e615194761d6ae576656bf107a546bd7b90f6` | [48490863099](https://github.com/rois1995/CFD_Lean/actions/runs/48490863099) |
| [#240](https://github.com/rois1995/CFD_Lean/pull/240) | `3d6de555a0e853bb7472dd0fc2e23172029038a0` | `178bdea1b40ed77be9381ab6f1fc49c63bb7e114` | [48491473944](https://github.com/rois1995/CFD_Lean/actions/runs/48491473944) |
| [#241](https://github.com/rois1995/CFD_Lean/pull/241) | `0b8ced26d7dff5ee8cbcd71352fd8c21096629ba` | `bd6a7c03a93d7af3850139776c014999faade644` | [48491519117](https://github.com/rois1995/CFD_Lean/actions/runs/48491519117) |

All twelve bound declarations are present in the pinned raw types and use
only the standard axioms in the inventory at the reviewed revision.

- **C1g-BAL accepted.** Four declarations use the returned boundary transfers
  from the executed fixed and materialized steps. The linear observation and
  Euler component results use the same balance. The fixed-triangle fixture
  produces means `(3/2, 63/16)` and total amount `75/8`.
- **C1g-PER accepted.** Six declarations cover positive generated volumes,
  metric closure and conservation in the shared periodic step. The sheared
  grid gives `(13/16, 33/16, −1/2, 21/8)` for advection and
  `(7/8, 9/4, 0, 15/8)` for Burgers. Both amounts are `5/4`. At the accepted
  revision, `FV2Driver.physics` uses `Periodic2D.advectionModel` and
  `FV.upwind (PeriodicMUSCL.dotPair velocity)`, and `FV2Driver.burgersPhysics`
  uses the `.periodicBurgers2D` profile and Rusanov transfer.
- **C1g-BC accepted.** Two declarations cover the exterior trace selection and
  constant preservation under cellwise signed closure. Changed inflow changes
  the second mean to `67/16`. Changed outflow leaves its transfer unchanged.
  Zero normal speed gives zero transfer for either exterior value. Reversing
  a normal violates closure and updates constant means to `(5/4, 1)`.

The proofs reuse the existing geometry, transfer, scatter and step
implementations. The guarantee is exact-real, with rational replay controls.
