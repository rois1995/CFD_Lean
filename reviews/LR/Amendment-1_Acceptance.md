# Independent LR amendment 1 implementation acceptance

The independent reviewer accepted LR-A1-K, LR-A1-A, LR-A1-O, LR-A1-R, LR-A1-Z and MD-MESH-LR
in [PR #111](https://github.com/rois1995/CFD_Lean/pull/111). The review required synchronization
with develop after E1S merged, and found no blocking discrepancy in the implementation.

| Review input | Revision |
|---|---|
| Reviewed implementation | `f2afc08d4e467310f7724f67ec11b8943001863e` |
| Reviewed base | `c8763d89d3702d020ca7ba95701b70c09088dc32` |
| Synchronized implementation | `1f457a522a63da207e7ba1548e4b42c9474888db` |
| Synchronized base | `f14570a8d83c5cf2b161f2f2575df44cfe1e474e` |
| Frozen amendment | `1a4f35d6814065b43f9abb711dcab5afc6d08098` |

Integration and Documentation CI passed on the reviewed head.
[Integration](https://github.com/rois1995/CFD_Lean/actions/runs/46473281916) ·
[Documentation](https://github.com/rois1995/CFD_Lean/actions/runs/46473282000)

Both checks also passed on the synchronized implementation.
[Integration](https://github.com/rois1995/CFD_Lean/actions/runs/46480539788) ·
[Documentation](https://github.com/rois1995/CFD_Lean/actions/runs/46480539796)

The accepted LR and MD-MESH source bodies and pre-existing theorem pins are unchanged. The
four chart API specialization equalities and the determinant equality are definitional supporting
lemmas. The seam generator is separate from the accepted mesh generator. Affine reproduction is
accepted for nonwrapping stencils and chart-local faces. The scope covers exact-real traces,
seam geometry, and real refinement of the indexed readings. Limiting, solver stepping and
machine arithmetic remain separate milestones.

The [amendment bindings](../../specifications/MD-linear-reconstruction-amendment-1-results.json) and
[MD-MESH-LR bindings](../../specifications/MD-periodic-mesh-results.json) are:

- LR-A1-K · `CFDLean.FixedMesh.Reconstruction.gradientOf_zero`, `CFDLean.FixedMesh.Reconstruction.gradientAt_constant`, `CFDLean.FixedMesh.Reconstruction.interiorTracesAt_constant`, `CFDLean.FixedMesh.Reconstruction.boundaryTraceAt_constant`
- LR-A1-A · `CFDLean.PeriodicMesh2D.chart_displacements`, `CFDLean.PeriodicMesh2D.chart_faceOffsets`, `CFDLean.PeriodicMesh2D.gradientAt_affine_chart`, `CFDLean.PeriodicMesh2D.affine_chart_traces`
- LR-A1-O · `CFDLean.FixedMesh.Reconstruction.traceAt_ownership`, `CFDLean.FixedMesh.Reconstruction.interiorTracesAt_reverse`
- LR-A1-R · `CFDLean.FixedMesh.Reconstruction.stencilAt_reindex`, `CFDLean.FixedMesh.Reconstruction.validStencilAt_reindex`, `CFDLean.FixedMesh.Reconstruction.gradientAt_reindex`, `CFDLean.FixedMesh.Reconstruction.interiorTracesAt_reindex`, `CFDLean.FixedMesh.Reconstruction.boundaryTraceAt_reindex`
- LR-A1-Z · `CFDLean.FixedMesh.Reconstruction.evaluateAt_zero`, `CFDLean.FixedMesh.Reconstruction.interiorTracesAt_zero`, `CFDLean.FixedMesh.Reconstruction.boundaryTraceAt_zero`
- MD-MESH-LR · `CFDLean.PeriodicMesh2D.liftedHead_sub_centroid`, `CFDLean.PeriodicMesh2D.displacement_det`, `CFDLean.PeriodicMesh2D.facePoint_offsets`, `CFDLean.Exec.Mesh2D.Periodic.seam_refines`
