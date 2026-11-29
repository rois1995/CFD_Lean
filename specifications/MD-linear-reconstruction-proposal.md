# Fixed-mesh 2D scalar linear reconstruction

**Decision requested.** Independently freeze LR-K, LR-A, LR-O, LR-R and LR-Z before Lean implementation.
Exact parent `00ed18172e9540e42a947e06a9c613c25e421fb8`. Reuse
[accepted fixed geometry and relabeling](../references/MD-fixed-geometry.md) and the
[oriented interface convention](../references/MD-fixed-mesh-assembly.md). This milestone ends at traces.
The [accepted first-order execution path](../references/MD-euler-fv2d.md) supplies the downstream consumer.

## Data and reconstruction

Use the accepted `FixedMesh.Geometry 2 C I B` for topology, volumes and oriented area vectors.
Reconstruction takes a separate view of points: a centroid `x_i ∈ ℝ²` per cell, a single evaluation point
`p_f ∈ ℝ²` per interior face and `q_b ∈ ℝ²` per boundary face. The view has no endpoints, measures,
normals, states or boundary conditions. Choose face midpoints in the control. The algebra works for the
supplied evaluation points and does not prove that they belong to the physical face.

The scalar input `u_i ∈ ℝ` is a value attached to the cell center. In the affine theorem it equals
the affine field evaluated at `x_i`. If `u_i` is interpreted as the mean of an affine field over a physical
cell, this equality holds at its true volume centroid. Computing centroids and integrating over cells are
outside the claim.

For each reconstructed cell `i`, supply an ordered pair `j_i,k_i` of local sample cells. Form the two
centroid displacements `d = x_j − x_i`, `e = x_k − x_i` and differences `r = u_j − u_i`,
`s = u_k − u_i`. Write `Δ = d_x e_y − d_y e_x`. Require `Δ ≠ 0` on each stencil used to form a trace.
This certifies two independent displacement directions. Stencil selection, adjacency requirements and conditioning
thresholds belong to later callers. Negative determinants are allowed. A singular stencil is outside the
gradient operator's certified domain. There is no implicit zero-gradient fallback.

Solve `d · g_i = r`, `e · g_i = s` by the explicit 2×2 formula

```text
g_i = ((e_y r − d_y s)/Δ, (d_x s − e_x r)/Δ).
```

The common face evaluation is `P_i(p) = u_i + g_i · (p − x_i)`. This evaluation and trace ownership can
consume a supplied gradient independently of how it was obtained. The concrete scalar operator above is the
only gradient producer in this milestone. An interior face ordered tail to head gets
`(P_tail(p_f), P_head(p_f))` in that order. Both traces use the same face point and their own centroid.
An exterior face gets `P_owner(q_b)` as its outward owner trace. The boundary realization will supply any
exterior state separately. No orientation sign enters the point evaluation.

## Claims to freeze

| ID | Exact-real claim | Proof route |
| --- | --- | --- |
| LR-K | Constant cell data yield zero reconstructed gradients on all valid stencils and the same constant on both interior traces and each outward owner trace. | The two differences vanish. Apply LR-Z. |
| LR-A | If all stencil data and the base value are sampled from an affine field `a + β · x`, a valid stencil recovers `g_i = β`. Evaluating at any point gives `a + β · p`. For an interior face with valid stencils on both sides the two results equal that value at the common point. Boundary owner evaluation is the same specialization. | Expand both differences and use the nonzero determinant. Cancel the base point in evaluation. |
| LR-O | Left uses the oriented tail and right the head. The boundary trace uses the outward owner. Reversing a stored interior face by swapping its endpoints and negating its area vector while keeping the point and all cell data fixed swaps the ordered pair. | Read the accepted endpoints. The area vector is absent from scalar evaluation. A numerical flux's antisymmetry is a separate result. |
| LR-R | For independent equivalences `c`, `e`, `b` of cells, interior faces and boundary faces, the displacement equations and determinant at `c i` are identical to those at `i`. The recovered gradient and evaluation at any fixed physical point agree. The ordered interior trace at `e f` and owner trace at `b j` agree componentwise with the originals. | Transport states and centroids by `c.symm`, face points by `e.symm` and `b.symm`, and map each ordered pair at the old cell forward by `c`. Read endpoints from `Geometry.reindex c e b`. This keeps the physical orientation and leaves the left and right slots in place. |
| LR-Z | With a supplied zero gradient, cell evaluation is its mean at every point. Zero gradients on both sides give the ordered piecewise-constant traces. The boundary case gives the owner mean. | The dot product with zero vanishes. No stencil or determinant hypothesis is needed. |

Keep the view, scalar gradient producer and trace evaluator in the mathematical discrete layer. A later MUSCL
implementation can supply a limited gradient and reuse the evaluation. A later nonlinear reconstruction can
reuse the oriented trace output contract even if it does not use a gradient. Neither case requires a generic
reconstruction hierarchy here. The mesh traversal, residual, time integrator and exact-real refinement are
separate layers.

## Independent exact control

Reuse the [four-cell patch topology](../benchmarks/ReviewCases/ScalarAdvection.lean). The four cell centers in
SW, SE, NW, NE order are `(1/2,1/2), (3/2,1/2), (1/2,3/2), (3/2,3/2)`. In cell order use
stencils `(1,3), (3,0), (0,3), (0,2)`, with determinants `(1,1,1,−1)`. Two stencils use a diagonal
sample. In the source face order `0→1, 2→3, 0→2, 1→3`, use the four edge midpoints.

| Data at the four cells | Gradients in cell order | Ordered interior traces in face order | East edge of cell 1 |
| --- | --- | --- | --- |
| `(9,9,9,9)` | All zero | All `(9,9)` | `9` |
| `(5,7,2,4)`, from `11/2 + 2x − 3y` | All `(2,−3)` | `(6,6), (3,3), (7/2,7/2), (11/2,11/2)` | `8` |
| `(1,3,2,7)`, non-affine | `(2,4), (2,4), (5,1), (5,1)` | `(2,2), (9/2,9/2), (3,3/2), (5,13/2)` | `4` |

For non-affine data, reversing `0→2` gives `(3/2,3)`. At the same face, using the point in place of
both offsets gives `(6,11/2)`. Substituting the owner centroid on both sides gives `(3,5/2)`.
Forcing the gradients to zero instead gives `(1,2)`. Reindex cells by `i ↦ (i+1) mod 4`,
interior faces by `f ↦ (f+3) mod 4` and boundary labels by `(i,side) ↦ (3−i,!side)`.
The relabeled non-affine pairs in increasing face order are
`(9/2,9/2), (3,3/2), (5,13/2), (2,2)`. The same physical east edge keeps its trace `4`.

Replay with `python3 benchmarks/ReviewCases/fixed_mesh_linear_oracle.py`. The oracle uses exact rational
elimination and fixed expected values. It exercises the proposed formulas on this finite example. The follow-up
must replay the same cases through the production definitions and prove the claims above separately.

This proposal contains no Lean result or implementation acceptance. The next PR assumes an independent,
exact-revision freeze. Solver stepping, limiting, boundary policies, executable adaptation, error or order estimates,
Euler reconstruction, WENO/TENO and machine arithmetic are separate work.
