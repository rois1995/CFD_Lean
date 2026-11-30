# Independent freeze of fixed-mesh linear reconstruction

The independent reviewer approved LR-K, LR-A, LR-O, LR-R and LR-Z as written, with no mandatory changes.

| Pin | Value |
| --- | --- |
| Reviewed revision | `2430f5d99417ce8e378eb152066e210acd067ba3` |
| Reviewed parent | `00ed18172e9540e42a947e06a9c613c25e421fb8` |
| Proposal SHA-256 | `9b8f35d6bd7a0be25f826b4555f23940fe88889bb71782553804bd4920bb1f17` |
| Oracle SHA-256 | `076065ab7f36b8b6c9bca724bc69d17254f2bfb02da7a757438a4abeec698dce` |

The freeze covers two non-collinear centroid displacements, exact scalar affine recovery, evaluation with
each cell's own offset, oriented interior and boundary ownership, independent relabelings, and zero-gradient
reduction. A determinant of either sign is valid. Affine mean interpretation uses true volume centroids.
The external review preserves the separation between the gradient producer and evaluator.

[Exact proposal](../../specifications/MD-linear-reconstruction-proposal.md) ·
[Exact rational oracle](../../benchmarks/ReviewCases/fixed_mesh_linear_oracle.py) ·
[PR #97 and external verdict](https://github.com/rois1995/CFD_Lean/pull/97)

Implementation review remains separate. Conditioning, boundary policies, limiting, solver stepping, systems,
executable refinement, nonlinear reconstruction and machine arithmetic remain outside the freeze.
