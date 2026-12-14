# Extend the finite-volume blocks

A production path combines a model, geometry, reconstruction, oriented
transfer, time tableau and output. Add a new capability at the interface
that owns it. Compose it with the existing blocks and keep driver changes
at case decoding, block selection and reporting.

| If you need to change… | Start from… | Establish… |
| --- | --- | --- |
| Physics or conserved components | `Model`, `Components` and the [physics-model guide](physics-model.md) | State operations, component round trips, admissibility and the oriented physical flux |
| Mesh or boundary data | `Mesh`, `CellIndex`, `IncidenceIndex` and `ExteriorTrace` in the [mesh](../../CFDLean/Exec/FV/Mesh.lean) and [kernel](../../CFDLean/Exec/FV/Kernel.lean) interfaces | Ownership, oriented occurrences, storage indices, positive measures, closure and the applicable exterior domain |
| Numerical transfer or signal rate | `NumericalTransfer` and the [flux guide](numerical-flux.md) | A transfer and rate defined on the same pair of traces and full oriented area |
| Reconstruction or quadrature | The shared reconstruction interface and [high-order interfaces](../../CFDLean/Exec/FV/Contracts/Blocks/HO/Interfaces.lean) | The actual samples and weights, the cell mean they reproduce, and the external and auxiliary occurrences |
| Time stepping | `ShuOsherTableau` and [tableau contracts](../../CFDLean/Exec/FV/Contracts/Blocks/Tableau.lean) | The FE and blend instructions, stage times, and the applicable assumptions at each executed stage |
| Case input or output metadata | The [case-file](case-files.md) and [manifest schema](manifest-schema.md) guides | Versioned decoding, selection rules, compatibility, and the actual evidence emitted by the selected path |

## Compose the first-order update

Use the [block contract interfaces](../../CFDLean/Exec/FV/Contracts/Blocks/Interfaces.lean)
to associate the chosen `ModelContract`, `FluxContract`,
`MeshContract` and `BoundaryContract` with the actual step. Use the
existing owner/neighbour orientation and occurrence-counted rate sum.
The [first-order construction](../../CFDLean/Exec/FV/Contracts/Blocks/FirstOrder.lean)
then consumes the local CFL condition. The [tableau contract](../../CFDLean/Exec/FV/Contracts/Blocks/Tableau.lean)
lifts admissible FE inputs through the selected convex stage blends.

For HLL, follow the path from the
[arithmetic-polymorphic kernel](../../CFDLean/Exec/FV/Instances/BurgersHLL.lean) through the
[exact-real refinement](../../CFDLean/Exec/FV/Contracts/Blocks/HLLX/Refinement.lean)
to the [driver bridges](../../CFDLean/Exec/FV/Contracts/Blocks/HLLX/DriverRefinement.lean).
The line, generated grid and indexed mesh use the shared transfer with
their respective geometry and selection adapters.

## Compose a reconstructed update

A `FaceQuadrature` selects evaluation points and their weights.
`ReconstructionSamples` and `ReconstructionContract` connect the evaluated
traces and weighted samples to the actual cell mean. A
`SubcellPartition` pairs the auxiliary transfers and identifies the external
face occurrences. `SubcellPartitionContract` expresses geometric closure
for each sample. Reuse the
[reconstructed update and CFL](../../CFDLean/Exec/FV/Contracts/Blocks/HO/Step.lean)
with the chosen flux and the [reconstructed tableau](../../CFDLean/Exec/FV/Contracts/Blocks/HO/Tableau.lean).
Feed the CFL and transfer from the same prepared stage whenever they use
the same reconstructed states. Refresh geometry-dependent setup when
connectivity, coordinates, areas or volumes change. Tables of converted
numeric literals depend on the arithmetic backend.
[Lean performance guide](../LEAN_PERFORMANCE.md)

## Verify the assembled path

1. Freeze any new scientific claim with its supported model, mesh, boundary,
   schedule and arithmetic scope. Bind results in the catalog.
2. Test the smallest meshes that exercise each orientation, repeated
   occurrence and boundary kind. Compare the selected block's outputs and
   stop diagnostics with an independent reference at the same executed stage.
3. Exercise the normal case-file entry point. Check unsupported combinations
   at decode time and verify the accepted combination in completed and
   stopped runs.
4. Record conditional exact-real claims and machine evidence in their own
   manifest fields. Use the [proposal-to-acceptance workflow](proposal-to-acceptance.md)
   and regenerate the [repository graphs](../graphs.md#regenerate-the-graphs).
