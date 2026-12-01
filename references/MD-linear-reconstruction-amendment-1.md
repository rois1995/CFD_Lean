# Periodic seam reconstruction proof map

The [independently frozen amendment](../reviews/LR/Amendment-1_Contract_Freeze.md) adds scalar traces
with incident offsets on the accepted periodic mesh. [Accepted LR](MD-linear-reconstruction.md)
and [accepted MD-MESH-G/I/X](MD-periodic-mesh.md) supply the chart API, incidence and indexed geometry.
The original definition files remain intact.

| Claim | Proof route |
| --- | --- |
| LR-A1-K | Both sampled differences vanish for constant data. The supplied displacement solve returns zero, then the two trace evaluators use LR-A1-Z with the local gradient hypotheses. |
| LR-A1-A | A nonwrapping stencil's lifted displacements equal its canonical centroid differences. The chart specialization of the gradient then reduces the proof to accepted LR affine recovery. Chart-local face offsets are ordinary midpoint differences at both endpoints. |
| LR-A1-O | The offset evaluators read the oriented incidence. Reversing a face swaps the endpoints and incident offsets, so the two scalar values exchange slots. |
| LR-A1-R | The sample cells move forward through the cell equivalence. The field and displacement rows move by inverse lookup. Both differences and the determinant agree, then the same coefficients recover the gradient. Geometry reindexing transports the trace slots. |
| LR-A1-Z | The dot product with zero vanishes and each incident trace reads its cell mean. |
| MD-MESH-LR | The accepted modular head index advances one coordinate. At a seam adding the corresponding period restores the lifted advance. The resulting vectors have determinant `q²` and give the two midpoint offsets. Each entry of the separate indexed generator agrees over ℝ. |

[Factored reconstruction](../CFDLean/Discrete/FixedMeshReconstructionSeam.lean) gives the determinant,
gradient, evaluation and trace specializations by definitional equality. The [periodic stencil](../CFDLean/Discrete/PeriodicMeshSeam.lean)
uses the accepted mesh coordinates. The [separate seam generator](../CFDLean/Exec/PeriodicMeshSeam.lean) uses
length-indexed `Values` vectors like the original mesh generator.

The [Lean replay](../benchmarks/ReviewCases/PeriodicMeshSeam.lean) checks exact seam geometry and scalar traces
against the rational [amendment oracle](../benchmarks/ReviewCases/lr_periodic_seam_oracle.py).
Affine reproduction applies to nonwrapping stencils and chart-local faces.
The implementation has [independent acceptance](../reviews/LR/Amendment-1_Acceptance.md).
This milestone ends at traces and exact-real stencil refinement.
