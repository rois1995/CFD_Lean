# Proposed LR amendment 1 for periodic seams

**Decision requested.** Independently freeze this scoped amendment before Lean implementation.
Exact parent `1035376b8328332c9c8f9d7922934cc2a45f2fec`.
The accepted [LR implementation](../reviews/LR/Acceptance.md) and
[MD-MESH-G/I/X implementation](../reviews/MD-MESH/Acceptance.md) are prerequisites.
The [draft result map](MD-linear-reconstruction-amendment-1-results.json) identifies the claims for this review.
MD-MESH-LR remains deferred in the accepted mesh result map until the amendment is implemented.

| Record | Revision |
| --- | --- |
| Original LR scientific freeze | `2430f5d99417ce8e378eb152066e210acd067ba3` |
| LR implementation as merged into develop | `0751beb5574361a9f602df7f69ddca9bbe88bc92` |
| LR implementation head at merge | `a93a23191041328ac022076962a70e4930018a6f` |

[Original contract](MD-linear-reconstruction-proposal.md) · [Original freeze](../reviews/LR/Contract_Freeze.md) ·
[LR result bindings](MD-linear-reconstruction-results.json) · [Periodic mesh proposal](MD-periodic-mesh-proposal.md)

## Change in scope

The original contract uses ordinary centroid differences and one chart point per face. On the proposed
periodic mesh, factor the existing gradient solve through two displacement vectors and two sampled
differences, and factor point evaluation through the existing dot product with a supplied offset.
The original API specializes those operations using ordinary chart differences and offsets. Preserve the
original theorem signatures, bindings and exact controls.

For `q = 1/N`, east and north sample labels are the respective head cells. Their displacements are
`d = (q,0)` and `e = (s q,q)`. At a seam the head's lifted center is its canonical center translated
by `(1,0)` for east or `(s,1)` for north. Prove that these translations recover the same displacements
and determinant `det(d,e) = q² > 0`. For a face with displacement `v`, supply `+v/2` at the tail and
`−v/2` at the head. Both offsets refer to the same physical midpoint in the owner's lift, relative to
the incident cell centers. The displayed midpoint remains a separate chart point. The accepted geometry
continues to own incidence and area vectors.

| Existing result | Proposed preservation |
| --- | --- |
| LR-K and LR-Z | Zero sampled differences give zero gradient on valid stencils. Supplying zero gradient gives the cell mean for any offset. |
| LR-A | For nonwrapping stencils the row displacements are ordinary centroid differences. Affine samples from that chart reproduce the gradient. At an interior face where both stencils and the face use the chart, both traces recover the common affine value. Applying the same affine formula across a seam with periodically identified data requires a separate compatibility assumption. |
| LR-O | Face reversal swaps endpoints and their associated offsets and reverses the area vector. Each offset stays attached to its incident cell. |
| LR-R | Transport the state and stencil rows by inverse cell lookup, sample labels by the forward cell map, and the two offsets by inverse face lookup with slots preserved. Reuse `Geometry.reindex`. |

The proposed MD-MESH-LR result would also refine the stencil labels and displacement and offset readings
of the arithmetic-polymorphic mesh generator over `ℝ`. The [exact oracle](../benchmarks/ReviewCases/periodic_mesh_oracle.py)
checks translated edges, both slot offsets, determinant and seam counterexamples. The [amendment oracle](../benchmarks/ReviewCases/lr_periodic_seam_oracle.py) adds exact scalar
trace controls. Replay both oracles through the production definitions after the freeze. No boundary policy, limiter,
Euler reconstruction or timestep claim is part of the amendment.
