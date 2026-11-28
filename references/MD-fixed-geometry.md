# Fixed geometry and relabeling proof map

The [FG-R contract](../specifications/MD-fixed-geometry-proposal.md) and [independent freeze](../reviews/FG/Contract_Freeze.md)
cover the cell residual and one explicit update. The implementation has [independent acceptance](../reviews/FG/Acceptance.md). `FixedMesh.Geometry` contains topology, cell volume and the interior
and boundary area vectors. `Geometry.reindex` delegates incidence transport to `Assembly.Interfaces.reindex`. Fields,
prescribed boundary data, and the timestep are separate inputs.

| Binding | Argument |
|---|---|
| `CFDLean.FixedMesh.residual_reindex` | Reindex the interior and boundary sums independently by finite equivalences. Endpoint comparison commutes with the cell equivalence, so the signed transfer at the corresponding cell is unchanged. Works for arbitrary additive commutative groups. |
| `CFDLean.FixedMesh.step_reindex` | Apply residual invariance, then cancel the inverse/forward cell-label lookup for the field and its volume. Positivity is the physical update hypothesis. The relabeling algebra uses equality of the corresponding volumes. |

`Geometry.closure_reindex` applies the residual result to area vectors. `Geometry.positive_reindex` transports the
volume certificate using the inverse cell map. [Generic implementation](../CFDLean/Discrete/FixedGeometry.lean)

`ScalarAdvection.geometryResidual` and `geometryStep` supply the geometry to the accepted scalar API. The supporting
`geometryResidual_reindex` theorem identifies each recomputed scalar face transfer with its original oriented value
before applying the generic theorem. [Scalar adapter](../CFDLean/Schemes/ScalarAdvectionGeometry.lean)

The [triangle and patch controls](../benchmarks/ReviewCases/ScalarAdvection.lean) check swapped volumes, shared flux,
residuals and updated means. The patch also checks all eight relabeled boundary transfers and their sum. The old
orientation-reversal theorem remains a separate operation. Array traversals, executable index validation and model
extensions have their own contracts.
