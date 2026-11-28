# Indexed fixed-mesh scalar advection

The [proposal](../specifications/MD-scalar-array-proposal.md) is pinned at
`c8f0fd8cc45b2f4f8d84e81a4e63ff68b40f5d27`, on geometry parent
`379a32e542d86cff5b7903c11cb5c4aaae94a0cc`. The owner authorized a provisional implementation for review.
The [independent acceptance](../reviews/FGA/Acceptance.md) records the contract freeze and implementation verdict.

| Claim | Path through the implementation |
|---|---|
| FGA-F | `geometry` interprets the stored indices, measures and area pairs. `interior_refines` and `boundary_refines` identify each computed transfer with the accepted scalar adapter. |
| FGA-R | `read_fold` measures the change at one cell for each processed face. `scatter_refines` uses it once per face stream for an arbitrary additive commutative group. |
| FGA-U | `step_refines` composes the scatter with the local volume update. `scalar_step_refines` supplies the scalar flux correspondence. |

[Kernel](../CFDLean/Exec/FixedMesh.lean) · [Exact-real proofs](../CFDLean/Exec/FixedMeshRefinement.lean) ·
[Result bindings](../specifications/MD-scalar-array-results.json)

The [rational replay](../benchmarks/ReviewCases/FixedMeshArray.lean) checks every face, residual and updated mean
on the unequal triangles and four-cell patch, both in their original order and after relabeling. It also checks
the weighted amounts, empty streams, tangential transport and malformed indices, measures and field shapes.
Compare the independent tables in the proposal with the [mathematical controls](../benchmarks/ReviewCases/ScalarAdvection.lean).
Build both with `lake build --wfail ReviewCases.FixedMeshArray ReviewCases.ScalarAdvection CFDLean.Exec.FixedMeshRefinement`.

The next Euler layer assumes this checked representation, generic state scatter and exact-real step correspondence.
Machine arithmetic error, reconstruction and mesh import remain separate milestones.
