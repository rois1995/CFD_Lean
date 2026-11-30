# Fixed-mesh 2D scalar linear reconstruction proof map

The [frozen LR contract](../specifications/MD-linear-reconstruction-proposal.md) and
[independent freeze record](../reviews/LR/Contract_Freeze.md) cover the exact-real
[reconstruction module](../CFDLean/Discrete/FixedMeshReconstruction.lean).
`Points` holds only centroids and face evaluation points. The accepted
[fixed geometry](MD-fixed-geometry.md) supplies incidence and oriented areas.
The evaluator takes a gradient independently of the non-collinear stencil producer.

| Claim | Proof route |
| --- | --- |
| LR-K | `gradient_constant` turns both sample differences into zero. `constant_traces` then applies the zero-gradient identities to the tails, heads and boundary owners. |
| LR-A | `gradient_affine` substitutes the affine data into the two numerators and cancels the nonzero determinant. `evaluate_affine` cancels the cell centroid in the offset. `affine_interiorTrace` needs valid stencils at the two endpoints, and `affine_boundaryTrace` needs one at the owner. `affine_traces` combines them when all cell stencils are valid. |
| LR-O | `trace_ownership` identifies the slots by accepted incidence. `interiorTraces_reverse` uses `Interfaces.reverse` and the corresponding area negation. The ordered pair swaps, with the physical point and cell data fixed. |
| LR-R | `stencil_data_reindex` transports both displacement equations. `determinant_reindex` and `validStencil_reindex` transport the determinant and its certificate. `gradient_reindex` and `evaluate_reindex` transport the recovered vector and evaluation. `interiorTraces_reindex` and `boundaryTrace_reindex` use the same cell map on both fields and accepted geometry. |
| LR-Z | `evaluate_zero`, `interiorTraces_zero` and `boundaryTrace_zero` identify the piecewise-constant values without assuming any stencil. |

The [exact Lean controls](../benchmarks/ReviewCases/FixedMeshReconstruction.lean) reuse the accepted
four-cell patch and pass the same data through the production functions. They check the positive
and negative determinants, face-local affine recovery in the presence of an unrelated singular stencil,
constant and affine samples, non-affine traces,
orientation reversal, wrong offsets, zero-gradient traces and independent relabeling. The separate
[Python oracle](../benchmarks/ReviewCases/fixed_mesh_linear_oracle.py) solves the same rational
gradient systems by elimination.

The affine claim uses values sampled at the supplied centers. For affine cell averages, those centers
must be the true volume centroids. The contract makes no conditioning, convergence or solver
claim. Limiting, boundary policies, systems, time stepping, executable refinement and machine arithmetic
belong to separate milestones. [LR implementation acceptance](../reviews/LR/Acceptance.md) covers the five frozen results.
