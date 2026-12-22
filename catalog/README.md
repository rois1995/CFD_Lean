# CFD_Lean theorem catalog (MC-C)

1282 promised theorems, grouped by layer.

## Rules

Each entry of `theorems.json` is one promised theorem: the 15 accepted M1 theorems (M1 has no result map; its
accepted list is the `#print axioms` list of the hash-pinned `Integrity.lean`, with IDs `M1-1`..`M1-6` for the
targets of `specifications/M1.md` and `M1-aux` for the finite-sum lemmas), every declaration bound in
`specifications/M2-results.json` .. `M5-results.json`, the FV1D, FVP, FVA, FVN and FVNA result maps, every theorem of `specifications/MC-N-results.json`, and the
121 paper-1 proofs bound in `specifications/JST1/P1-results.json` .. `P8-results.json` (IDs `P1-x.y` .. `P8-x.y`).

**Status.** `accepted`: M1-M4, independently accepted (`reviews/*/Acceptance.md`). `pending`: M5, implemented,
independent review pending. FV1D is independently accepted (`reviews/FV1D/Acceptance.md`). FVN (FV1D on a
non-uniform periodic 1D mesh, `specifications/FV1D-nonuniform-results.json`) is `pending`: implemented, independent
review pending. FVNA is independently accepted (`reviews/FVNA/Acceptance.md`). `candidate`: MC-N, moved from JST_Paper_Lean on branch `mc-n`, not yet merged to `main`;
JST1, the paper-1 statements folded from JST_Paper_Lean by MR-2 and the P4-P8 statements written here (self-checked,
AI-reviewed, not independently accepted). The 37 JST1 proofs whose statement is an MC-N theorem delegate to it and carry its layer, tags and summary.

**Layer** (by the mathematical object a statement is about, not by milestone or module):

| Layer | Content |
|---|---|
| Foundations | Generic algebra and analysis: sums of squares, dot products, state coordinates, unit normals, log mean. |
| Geometry | Simplices and meshes: P1 simplex calculus, facet vectors, median-dual flags, interfaces, patches, volumes, boundary records, used nodes, facet/side balance, pulling splits of mixed cells. |
| Discrete operators | Mesh operators independent of the flux function: edge incidence and assembly, P1/SBP operators (c, B, beta, defect), Galerkin and finite-volume residual identities, edge dissipation tensors. |
| Entropy framework | Entropy production and conservation identities of pair fluxes and boundary closures. |
| Physics models | Ideal-gas Euler states, admissibility, entropy variables, physical flux and Jacobian, Roe averages, linearization and eigenstructure; the Navier-Stokes viscous matrix, wall conditions and the SST model. |
| Schemes | Numerical fluxes and their residuals: Roe flux, Roe edge/boundary transfers, boundary kinds, closures, residual balances, constant-state and free-stream consistency, JST dissipation coefficients, viscous and wall element terms, entropy bounds of the complete scheme. |
| Time | The explicit Euler update, amounts, conservation balances and step controls. |
| Execution | Executable array kernels and their refinement to the mathematical schemes (Burgers E0, E0b, E0c). |

**Method tags** (`FEM`, `FVM`, both, or `method-free`):

- `FEM`: statements about Galerkin / P1-basis / SBP-operator objects (Galerkin residual, `c_ik`, boundary matrix `B`,
  `beta_i`, closed vertices of the P1 operator). Tagged `FEM` and `FVM` when the statement also involves the
  finite-volume side: an FV <-> Galerkin equivalence, dual edge normals `n_ik`, or median-dual facets.
- `FVM`: median-dual geometry (flags, interfaces, patches, dual volumes, boundary records), interface/edge fluxes
  and edge dissipation, assembly and incidence, boundary transfers and closures, residual balances, and the time
  update on dual volumes.
- `method-free`: pure algebra/analysis of states, fluxes, the Roe matrix, the log mean, single-simplex calculus,
  primal-mesh combinatorics and facet/side balance, entropy-production calculus, and the pointwise Euler step.
- Entropy statements about one pair of states (a pair flux, its production) are `method-free`; sums over the nodes or
  pairs of a mesh, or semi-discrete rates over dual volumes `V_i`, are `FVM`.

**Burgers** (milestones `B0` .. `B4`, `B3b`, `E0`, `E0b`, `E0c`, status `accepted`: implementation accepted, see `reviews/Burgers-Implementation/Review.md`). The declarations
bound in `specifications/Burgers-B0-results.json` .. `Burgers-B4-results.json`, `Burgers-B3b-results.json`, `Burgers-E0-results.json`, `Burgers-E0b-results.json` and `Burgers-E0c-results.json`: the scalar two-point-flux finite-volume
core on a periodic grid, the incremental-form stability lemmas, the convexity of bounded states and of the total
variation, the MUSCL reconstruction with a limiter certificate (Discrete operators), the flux certificates and the
Burgers Rusanov flux (Schemes), the Forward Euler step, its stability under a CFL hypothesis, the generic SSP
Runge-Kutta composition and the multi-step results (Time), the entropy certificates of a two-point flux and the
semidiscrete entropy inequalities (Entropy framework), the refinement of the executable array kernel (Execution). `FVM` marks the periodic finite-volume statements; the
generic time-stepping statements are `method-free`.

**U2.** KU2 lists the accepted indexed 2D layer, compatibility and exact-real refinement theorems.
The binary replay and driver controls are recorded separately under KU2-D.

**High-order binary64.** HO64 lists the shared SSPRK3 reference and the weighted certificate bindings for uniform
periodic Burgers. The result map records scientific acceptance and the driver checks native qualification at execution.

**Fully discrete entropy.** C5 binds the exact first-order Rusanov balance, the shared SSPRK2 and SSPRK3
extensions, and the checked global high-order criterion and fallback. The machine replay measures an arithmetic
defect separately.

**Multidimensional binary64.** MD64 binds periodic Cartesian Burgers and Euler, periodic line Euler, and the
first-order Euler physical-entropy conditions. The qualification controls check each saved binary64 prefix.

**Shared results.** A theorem can support a second result ID. Both IDs appear on its catalog row
and the declaration has one raw-type pin.

**Source.** The contract or result map and the result ID (with stage, or the JST statement for MC-N and JST1).

Generated by `python3 scripts/catalog.py` from `theorems.json`; `scripts/verify.py` checks coverage, tag values and
that this file equals the generated text. Do not edit by hand.

## Counts

| Layer | Theorems | FEM | FVM | FEM + FVM | method-free |
|---|---:|---:|---:|---:|---:|
| Foundations | 12 | 0 | 0 | 0 | 12 |
| Geometry | 111 | 0 | 79 | 4 | 28 |
| Discrete operators | 144 | 10 | 115 | 19 | 0 |
| Entropy framework | 62 | 0 | 52 | 0 | 10 |
| Physics models | 104 | 0 | 5 | 0 | 99 |
| Schemes | 175 | 7 | 150 | 7 | 11 |
| Time | 152 | 0 | 125 | 0 | 27 |
| Execution | 522 | 0 | 500 | 0 | 22 |
| **Total** | 1282 | 17 | 1026 | 30 | 209 |

| Method tag | Theorems carrying it |
|---|---:|
| FEM | 47 |
| FVM | 1056 |
| method-free | 209 |

| Milestone | Status | Theorems |
|---|---|---:|
| M1 | accepted | 15 |
| M2 | accepted | 66 |
| M3 | accepted | 51 |
| M4 | accepted | 39 |
| M5 | accepted | 43 |
| MC-N | candidate | 37 |
| B0 | accepted | 12 |
| B1 | accepted | 9 |
| B2 | accepted | 23 |
| B3 | accepted | 24 |
| B4 | accepted | 14 |
| E0 | accepted | 9 |
| E0b | accepted | 14 |
| B3b | accepted | 40 |
| E0c | accepted | 19 |
| JST1 | candidate | 121 |
| FV1D | accepted | 4 |
| FVP | accepted | 1 |
| FVA | accepted | 3 |
| FVN | accepted | 17 |
| FVNA | accepted | 20 |
| E1 | accepted | 1 |
| FVT | accepted | 5 |
| WENO | accepted | 17 |
| MD | accepted | 4 |
| SA | accepted | 8 |
| FG | accepted | 2 |
| FGA | accepted | 4 |
| E2 | accepted | 6 |
| FV1D-U | accepted | 27 |
| KU2 | accepted | 25 |
| U3-E1 | accepted | 1 |
| U3-E1P | accepted | 1 |
| U3-E1S | accepted | 1 |
| U3-E1M | accepted | 1 |
| U3-E1I-B | accepted | 1 |
| U3-E1I-M | accepted | 3 |
| U3-E1E | accepted | 3 |
| U3-E1W-B | accepted | 4 |
| C1 | accepted | 19 |
| BLK | accepted | 45 |
| BLK-HLLX | accepted | 20 |
| BLK-HO | accepted | 60 |
| HO64 | accepted | 6 |
| C5 | accepted | 10 |
| MD64 | accepted | 25 |
| F7 | candidate | 24 |
| F8 | candidate | 32 |
| F9 | candidate | 59 |

## Foundations (12)

| Theorem | ID | Methods | Status | Summary |
|---|---|---|---|---|
| `CFDLean.squareSum_mul` | M1-aux | method-free | accepted | Scaling a vector by a multiplies its sum of squares by a². |
| `CFDLean.squareSum_div` | M1-aux | method-free | accepted | Dividing a vector by a divides its sum of squares by a². |
| `CFDLean.dot_add` | M1-6 | method-free | accepted | The dot product is additive in its second argument. |
| `CFDLean.dot_mul` | M1-6 | method-free | accepted | The dot product is homogeneous in its second argument. |
| `CFDLean.Coordinates.decode_encode` | M2-J | method-free | accepted | Decoding the five-coordinate encoding of a 3D conservative state returns the state. |
| `CFDLean.Coordinates.encode_decode` | M2-J | method-free | accepted | Encoding a decoded five-coordinate vector returns the vector. |
| `CFDLean.Coordinates.unitNormal_dot_self` | M2-J | method-free | accepted | The unit normal of a nonzero area vector has unit length. |
| `CFDLean.Num.logMean_properties` | MC-N.P1-2.4 | method-free | candidate | The logarithmic mean of two positive numbers is symmetric, positive, equals a at a = b, and satisfies b − a = L(a,b)(log b − log a). |
| `CFDLean.JST1.Proofs.p1_2_4` | P1-2.4 | method-free | candidate | The logarithmic mean of two positive numbers is symmetric, positive, equals a at a = b, and satisfies b − a = L(a,b)(log b − log a). |
| `CFDLean.JST1.Proofs.p3_12_3` | P3-12.3 | method-free | candidate | A weighted sum of nonnegative forms with weight at least 1/16 on one element is at least 1/16 of that element's form. |
| `CFDLean.JST1.Proofs.p4_16_2` | P4-16.2 | method-free | candidate | A symmetric, consistent two-point flux that is C² near the diagonal differs from the mean flux by O(\|u_k − u_i\|²). |
| `CFDLean.JST1.Proofs.p5_19_1` | P5-19.1 | method-free | candidate | The logarithmic mean is Cⁿ for every n on (0,∞)², across the diagonal a = b (L(a,b) = a·E(ln b − ln a) with E(t) = (eᵗ−1)/t analytic). |

## Geometry (111)

| Theorem | ID | Methods | Status | Summary |
|---|---|---|---|---|
| `CFDLean.MedianDual.faceVector_sum` | M3-G | method-free | accepted | The four face area vectors of a tetrahedron sum to zero. |
| `CFDLean.MedianDual.flagBoundary_sum` | M3-G | FVM | accepted | The boundary area vectors of each median-dual flag tetrahedron sum to zero. |
| `CFDLean.MedianDual.outwardTriangle_dot` | M3-G | FVM | accepted | The outward dual triangle of a flag dotted with its edge vector is one 24th of six times the tetrahedron volume. |
| `CFDLean.MedianDual.localInterface_reverse` | M3-G | FVM | accepted | Local median-dual interface vectors are antisymmetric in their two nodes. |
| `CFDLean.MedianDual.localPatch_eq` | M3-G | FVM | accepted | A local boundary patch is one third of the face vector, or zero at the vertex opposite the face. |
| `CFDLean.MedianDual.sum_internal_one` | M3-G | FVM | accepted | The first family of internal flag faces cancels when summed over the flags of a vertex. |
| `CFDLean.MedianDual.sum_internal_two` | M3-G | FVM | accepted | The second family of internal flag faces cancels when summed over the flags of a vertex. |
| `CFDLean.MedianDual.flag_boundaries_identify` | M3-G | FVM | accepted | The flag boundary vectors of a vertex sum to its local hull vector. |
| `CFDLean.MedianDual.localHull_identification` | M3-G | FVM | accepted | The local hull vector of a vertex is the sum of its interface vectors and boundary patches. |
| `CFDLean.MedianDual.local_closure` | M3-G | FVM | accepted | In one tetrahedron the interface vectors and boundary patches of each vertex sum to zero. |
| `CFDLean.MedianDual.MeshData.mem_faceNodes` | M3-G | method-free | accepted | A node lies on face j of a cell iff it is a cell vertex other than vertex j. |
| `CFDLean.MedianDual.MeshData.face_membership` | M3-G | method-free | accepted | A three-node set lies in a cell iff it is one of the cell's faces. |
| `CFDLean.MedianDual.MeshData.faceArea_cancel` | M3-G | method-free | accepted | On a conforming mesh two distinct occurrences of the same primal face have opposite area vectors. |
| `CFDLean.MedianDual.MeshData.assembledArea_reverse` | M3-G | FVM | accepted | Assembled median-dual edge area vectors are antisymmetric. |
| `CFDLean.MedianDual.MeshData.assembledArea_row` | M3-G | FVM | accepted | The assembled areas at a node sum to its local interface vectors summed over all cells. |
| `CFDLean.MedianDual.MeshData.edge_incidence_sum` | M3-G | FVM | accepted | The incidence-signed edge areas at a node equal the row sum of assembled areas. |
| `CFDLean.MedianDual.MeshData.ownedPatch_local` | M3-G | FVM | accepted | The patch area a node owns on a face occurrence is the corresponding local patch. |
| `CFDLean.MedianDual.MeshData.interior_cancel` | M3-G | FVM | accepted | On a conforming mesh the patches on interior faces cancel at every node. |
| `CFDLean.MedianDual.MeshData.boundaryKey_injective` | M3-G | FVM | accepted | A boundary record is determined by its face and owner key. |
| `CFDLean.MedianDual.MeshData.boundaryKey_range` | M3-G | FVM | accepted | Boundary keys are exactly the pairs of a face used once and a node on that face. |
| `CFDLean.MedianDual.MeshData.all_patches_boundary` | M3-G | FVM | accepted | On a conforming mesh all patches at a node sum to the areas of its boundary records. |
| `CFDLean.MedianDual.MeshData.metric_closed` | M3-G | FVM | accepted | On a conforming mesh the median dual of every node is metrically closed (zero metric defect). |
| `CFDLean.MedianDual.flag_card` | M3-V | FVM | accepted | A tetrahedron has 24 median-dual flags. |
| `CFDLean.MedianDual.vertexFlags_card` | M3-V | FVM | accepted | Each tetrahedron vertex has 6 median-dual flags. |
| `CFDLean.MedianDual.flag_determinant` | M3-V | FVM | accepted | Each flag's signed six-volume is its frame sign times one 24th of the tetrahedron's. |
| `CFDLean.MedianDual.flag_volume` | M3-V | FVM | accepted | Each flag's volume is one 24th of the tetrahedron's volume. |
| `CFDLean.MedianDual.localDualVolume_eq` | M3-V | FVM | accepted | The local dual volume of a vertex in a tetrahedron is a quarter of its volume. |
| `CFDLean.MedianDual.MeshData.dualVolume_formula` | M3-V | FVM | accepted | A node's dual volume is the sum of Vol(T)/4 over its incident cells. |
| `CFDLean.MedianDual.MeshData.dualVolume_pos` | M3-V | FVM | accepted | Used nodes have positive dual volume. |
| `CFDLean.MedianDual.MeshData.dualVolume_unused` | M3-V | FVM | accepted | Unused nodes have zero dual volume. |
| `CFDLean.MedianDual.MeshData.volume_partition` | M3-V | FVM | accepted | On a conforming mesh the dual volumes sum to the total cell volume. |
| `CFDLean.Boundary.boundary_record_unique` | M4-B | FVM | accepted | A boundary record is determined by its primal face and owner node. |
| `CFDLean.Boundary.boundary_record_range` | M4-B | FVM | accepted | Boundary records exist exactly for the faces used once and the nodes on them. |
| `CFDLean.Time.mesh_used_volume_pos` | M5-V | FVM | accepted | Used nodes have positive dual volume. |
| `CFDLean.Time.tail_used` | M5-V | FVM | accepted | The tail of every edge is a used node. |
| `CFDLean.Time.head_used` | M5-V | FVM | accepted | The head of every edge is a used node. |
| `CFDLean.Time.owner_used` | M5-V | FVM | accepted | The owner of every boundary record is a used node. |
| `CFDLean.Num.Simplex.calculus` | MC-N.P1-5.1 | method-free | candidate | On a nondegenerate simplex the P1 gradients sum to zero, are dual to the edges, reproduce the identity, and the facet vectors sum to zero. |
| `CFDLean.Num.Simplex.facet_cross3` | MC-N.P3-11.2 | method-free | candidate | A tetrahedron facet vector is half the cross product of two facet edges oriented away from the opposite vertex; neighbours across a triangle have opposite facet vectors. |
| `CFDLean.Num.Simplex.facet_perp2` | MC-N.P3-11.2b | method-free | candidate | A triangle facet vector is the rotated facet edge pointing away from the opposite vertex. |
| `CFDLean.Num.pathSimplex_nonobtuse` | MC-N.P3-12.5 | method-free | candidate | Every Kuhn tetrahedron of a brick is nondegenerate with pairwise nonpositive gradient products (no obtuse dihedral angle). |
| `CFDLean.Num.WMesh.dissGeom_edge` | MC-N.P1-5.2 | FVM | candidate | Dual normals satisfy n·e = 2μ > 0 on edges, and the edge projection ν is a positive multiple of e with \|ν\| = n·e/\|e\|. |
| `CFDLean.Num.WMesh.dissGeom_outer` | MC-N.P1-5.3 | FEM + FVM | candidate | The Galerkin coefficients give Σ c⊗e = V·I, dual normals give Σ n⊗e = 2V·I at closed vertices, and the dual volumes sum to \|Ω\|. |
| `CFDLean.Num.WMesh.dissGeom_calibration` | MC-N.P1-5.4 | FVM | candidate | At closed vertices the edge-projected tensor G(ν) has trace 2dV and G(n) has trace at least 2dV, with equality iff every normal is a nonnegative multiple of its edge. |
| `CFDLean.Num.WMesh.facetBalanced_of_sideBalanced` | MC-N.P3-11.4 | method-free | candidate | On a mesh of nondegenerate tetrahedra side balance implies facet balance. |
| `CFDLean.Num.WMesh.facetBalanced_of_sideBalanced2` | MC-N.P3-11.4b | method-free | candidate | On a mesh of nondegenerate triangles side balance implies facet balance. |
| `CFDLean.Num.dualFacets_grad` | MC-N.P1-5.6 | FEM + FVM | candidate | The median-dual facets of a tetrahedron (and of a triangle) are (\|T\|/(d+1))(g_k − g_i) in terms of P1 gradients. |
| `CFDLean.JST1.Proofs.p1_5_1` | P1-5.1 | method-free | candidate | On a nondegenerate simplex the P1 gradients sum to zero, are dual to the edges, reproduce the identity, and the facet vectors sum to zero. |
| `CFDLean.JST1.Proofs.p1_5_2` | P1-5.2 | FVM | candidate | Dual normals satisfy n·e = 2μ > 0 on edges, and the edge projection ν is a positive multiple of e with \|ν\| = n·e/\|e\|. |
| `CFDLean.JST1.Proofs.p1_5_3` | P1-5.3 | FEM + FVM | candidate | The Galerkin coefficients give Σ c⊗e = V·I, dual normals give Σ n⊗e = 2V·I at closed vertices, and the dual volumes sum to \|Ω\|. |
| `CFDLean.JST1.Proofs.p1_5_4` | P1-5.4 | FVM | candidate | At closed vertices the edge-projected tensor G(ν) has trace 2dV and G(n) has trace at least 2dV, with equality iff every normal is a nonnegative multiple of its edge. |
| `CFDLean.JST1.Proofs.p1_5_4b` | P1-5.4b | FVM | candidate | On the Cartesian model with box-dual vectors the edge tensors satisfy G(ν) = G(n) = 2V I. |
| `CFDLean.JST1.Proofs.p1_5_6` | P1-5.6 | FEM + FVM | candidate | The median-dual facets of a tetrahedron (and of a triangle) are (\|T\|/(d+1))(g_k − g_i) in terms of P1 gradients. |
| `CFDLean.JST1.Proofs.p3_11_2` | P3-11.2 | method-free | candidate | A tetrahedron facet vector is half the cross product of two facet edges oriented away from the opposite vertex; neighbours across a triangle have opposite facet vectors. |
| `CFDLean.JST1.Proofs.p3_11_3` | P3-11.3 | method-free | candidate | The pulling splits of hexahedron, prism, pyramid and quadrilateral use both diagonals of each quadrilateral face equally often, one per split. |
| `CFDLean.JST1.Proofs.p3_12_1` | P3-12.1 | method-free | candidate | Half of the 64 hexahedron pulling splits contain a sliver, and each of the 8 slivers lies in 4 splits (weight 1/16). |
| `CFDLean.JST1.Proofs.p3_12_2` | P3-12.2 | method-free | candidate | As the brick thickness tends to zero, two dihedral angles of the sliver tend to 180°. |
| `CFDLean.JST1.Proofs.p3_12_4` | P3-12.4 | method-free | candidate | The neighbour-fan splits of the hexahedron form 4 Kuhn triangulations, face balanced and symmetric; on prisms and pyramids all pulling splits. |
| `CFDLean.JST1.Proofs.p3_12_5` | P3-12.5 | method-free | candidate | Every Kuhn tetrahedron of a brick is nondegenerate with pairwise nonpositive gradient products (no obtuse dihedral angle). |
| `CFDLean.JST1.Proofs.p3_11_2b` | P3-11.2b | method-free | candidate | A triangle facet vector is the rotated facet edge pointing away from the opposite vertex. |
| `CFDLean.JST1.Proofs.p3_11_4` | P3-11.4 | method-free | candidate | On a mesh of nondegenerate tetrahedra side balance implies facet balance. |
| `CFDLean.JST1.Proofs.p3_11_4b` | P3-11.4b | method-free | candidate | On a mesh of nondegenerate triangles side balance implies facet balance. |
| `CFDLean.JST1.Proofs.p3_11_5` | P3-11.5 | method-free | candidate | Pulling splits are pseudomanifolds: an interior triangle bounds two sub-tetrahedra, a triangle on the cell boundary one. |
| `CFDLean.JST1.Proofs.p3_11_6` | P3-11.6 | method-free | candidate | With equal split weights each triangle of a quadrilateral cell face has total weight 1/2 and each triangular face weight 1. |
| `CFDLean.JST1.Proofs.p3_11_7` | P3-11.7 | method-free | candidate | In affine cells the pulling-split tetrahedra are nondegenerate, lie on opposite sides of shared interior triangles, and boundary ones lie on the centroid side. |
| `CFDLean.JST1.Proofs.p3_11_8` | P3-11.8 | method-free | candidate | A conforming mesh of affine hexahedra, prisms and pyramids averaged over pulling splits is a valid facet-balanced weighted tetrahedral mesh. |
| `CFDLean.JST1.Proofs.p4_16_4` | P4-16.4 | FVM | candidate | On the face vector the dissipation sum is at least Σ c̄ (n·e) sec ϑ, which is unbounded at fixed \|Ω\| on stretched triangles. |
| `CFDLean.JST1.Proofs.p6_21_1` | P6-21.1 | method-free | candidate | The closed simplex (convex hull of the vertices) is where all barycentric coordinates are ≥ 0, and its Lebesgue measure is \|det(x_β − x_0)\|/d!. |
| `CFDLean.JST1.Proofs.p6_21_2` | P6-21.2 | method-free | candidate | Each barycentric coordinate of a nondegenerate simplex is integrable on it and ∫_T φ_b = \|T\|/(d+1) = m_T. |
| `CFDLean.JST1.Proofs.p7_22_1` | P7-22.1 | method-free | candidate | In a cell with free vertex positions whose pulling sub-tetrahedra all keep one orientation, sub-tetrahedra sharing an interior triangle lie on opposite sides, and those at a cell-face triangle on one side. |
| `CFDLean.JST1.Proofs.p7_22_2` | P7-22.2 | FVM | candidate | A mesh of general hexahedra, prisms and pyramids, split-oriented and conforming at the sub-tetrahedron level, averaged over its pulling splits, is valid and facet balanced. |
| `CFDLean.JST1.Proofs.p7_22_3` | P7-22.3 | FVM | candidate | Affine cells are split-oriented and centroid conformity implies sub-tetrahedron conformity, so the affine result P3-11.8 is a special case of P7-22.2. |
| `CFDLean.JST1.Proofs.p7_22_4` | P7-22.4 | FVM | candidate | A twisted cube (top face turned, cos θ = 3/5) is a valid trilinear hexahedron but has inverted pulling sub-tetrahedra; its one-cell mesh is not facet balanced and the boundary formula of β fails. |
| `CFDLean.JST1.Proofs.p8_23_1` | P8-23.1 | method-free | candidate | A valid trilinear hexahedron with its top face turned by about 106 degrees has a neighbour-fan (Kuhn) split that is not a triangulation of the cell. |
| `CFDLean.JST1.Proofs.p8_23_2` | P8-23.2 | FVM | candidate | A conforming 8-cell mesh of valid hexahedra has an interior vertex (13) whose averaged vertex normals sum to (0, 0, 7/30), not zero. |
| `CFDLean.PeriodicMesh2D.closure` | MD-MESH-G | FVM | accepted | Oriented area vectors have zero cellwise closure on the periodic grid. |
| `CFDLean.PeriodicMesh2D.volume_geometry` | MD-MESH-G | FVM | accepted | Lifted Lebesgue measure equals the specified positive cell volume. |
| `CFDLean.PeriodicMesh2D.position_integrable` | MD-MESH-G | FVM | accepted | The position field is integrable on each lifted cell. |
| `CFDLean.PeriodicMesh2D.centroid_integral` | MD-MESH-G | FVM | accepted | The normalized first moment equals the canonical cell centroid. |
| `CFDLean.PeriodicMesh2D.midpoint` | MD-MESH-G | FVM | accepted | The indexed face point is the midpoint of the corresponding lifted edge. |
| `CFDLean.PeriodicMesh2D.midpoint_in_edge` | MD-MESH-G | FVM | accepted | The canonical face point belongs to its lifted edge segment. |
| `CFDLean.PeriodicMesh2D.rotated_area` | MD-MESH-G | FVM | accepted | The indexed area vector is the clockwise rotation of the lifted edge tangent. |
| `CFDLean.PeriodicMesh2D.meshScale_eq` | MD-MESH-G | FVM | accepted | The longest Euclidean edge has length q times sqrt(1+s squared). |
| `CFDLean.PeriodicMesh2D.neighbor_ne` | MD-MESH-I | FVM | accepted | Periodic neighbors differ from their owners when N is at least two. |
| `CFDLean.PeriodicMesh2D.index_records` | MD-MESH-I | FVM | accepted | Row-major cell IDs and the two face blocks give the periodic endpoints. |
| `CFDLean.PeriodicMesh2D.orientation_reindex` | MD-MESH-I | FVM | accepted | Relabeling transports endpoints and preserves the oriented area vector. |
| `CFDLean.PeriodicMesh2D.chart_displacements` | LR-A1-A | FVM | accepted | Nonwrapping stencil rows are canonical centroid differences. |
| `CFDLean.PeriodicMesh2D.chart_faceOffsets` | LR-A1-A | FVM | accepted | Chart-local face offsets use the two canonical centroids. |
| `CFDLean.PeriodicMesh2D.gradientAt_affine_chart` | LR-A1-A | FVM | accepted | A nonwrapping stencil recovers the canonical affine gradient. |
| `CFDLean.PeriodicMesh2D.affine_chart_traces` | LR-A1-A | FVM | accepted | Both chart-local traces agree with the affine midpoint value. |
| `CFDLean.PeriodicMesh2D.liftedHead_sub_centroid` | MD-MESH-LR | FVM | accepted | The periodic lifted head advances by the prescribed displacement. |
| `CFDLean.PeriodicMesh2D.displacement_det` | MD-MESH-LR | FVM | accepted | The east and north displacement determinant is the positive squared spacing. |
| `CFDLean.PeriodicMesh2D.facePoint_offsets` | MD-MESH-LR | FVM | accepted | Both incident offsets reach the midpoint in the same lift. |
| `CFDLean.Exec.FV.Contracts.Blocks.periodic1D_meshContract` | BLK-INST | FVM | accepted | The periodic line with positive cell widths satisfies the mesh contract. |
| `CFDLean.Exec.FV.Contracts.Blocks.indexed_meshContract` | BLK-INST | FVM | accepted | Positive volumes and fixed mesh closure instantiate the indexed mesh contract. |
| `CFDLean.Exec.FV.Contracts.Blocks.generatedPeriodic2D_meshContract` | BLK-INST | FVM | accepted | The generated periodic grid with at least two cells per direction satisfies the mesh contract for any shear. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.generated_measures` | BLK-HLLX-PATH | FVM | accepted | The generated real grid has the executable volumes and oriented areas used by the periodic interval theorem. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.checkedGeometry_incidentEdges` | F8-GEOMETRY | FVM | candidate | Checked external incidences carry their geometric outward vector and edge midpoint. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.patchPartition_sound` | F8-GEOMETRY | FVM | candidate | Summing the patch partition recovers each external transfer exactly once. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.lineEulerEmbedding_agrees` | F8-GEOMETRY | FVM | candidate | A coordinate-aligned planar physical flux equals the embedded Euler line flux. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.lineEulerFE_agrees` | F8-GEOMETRY | FVM | candidate | The planar transfer update commutes with the Euler line embedding. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.lineEulerTableau_agrees` | F8-GEOMETRY | FVM | candidate | Compatible embedded FE actions give the same result under the shared tableau. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.polygon_geometry_sound` | F9-INDEXED-POLYGON-GEOMETRY | FVM | candidate | Checked rational polygons give positive exact volumes, oriented incidence, an edge partition and closure. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.check_geometry_quad_projection` | F9-INDEXED-QUAD-PROJECTION | FVM | candidate | The quadrilateral witness wrapper returns the original geometric check result with the same error outcomes. |
| `CaseFile.Indexed.indexed_topology_observations_eq` | F9-INDEXED-LEGACY-TOPOLOGY | FVM | candidate | The shared indexed topology preserves the legacy node locations, cell node order and face edge index. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.affine_chart_partition` | F9-QUAD-CHART-NORMALIZATION | FVM | candidate | The checked logical edge partition has exactly one occurrence after transporting each side to its raw corner label. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.affine_quad_area_map` | F9-QUAD-AFFINE-ROTATION | FVM | candidate | An affine chart transports an edge area vector by the cofactor matrix. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.affine_quad_volume` | F9-QUAD-AFFINE-ROTATION | FVM | candidate | The signed quadrilateral volume scales by the determinant of its affine chart. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.affine_chart_common_point` | F9-QUAD-AFFINE-ROTATION | FVM | candidate | Two checked incidences share the mapped quadrature point at the same transverse abscissa. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.affine_sample_moment_transport` | F9-QUAD-AFFINE-ROTATION | FVM | candidate | Affine coordinates preserve the weighted point on a segment. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.affine_barth_jespersen_projection` | F9-QUAD-AFFINE-ROTATION | FVM | candidate | Projection of a logical covector equals the physical inverse-transpose projection on the mapped displacement. |

## Discrete operators (144)

| Theorem | ID | Methods | Status | Summary |
|---|---|---|---|---|
| `CFDLean.Assembly.incidence_tail` | M3-I | FVM | accepted | Edge incidence is +1 at the tail node. |
| `CFDLean.Assembly.incidence_head` | M3-I | FVM | accepted | Edge incidence is −1 at the head node. |
| `CFDLean.Assembly.incidence_other` | M3-I | FVM | accepted | Edge incidence is 0 at a node that is neither tail nor head. |
| `CFDLean.Assembly.incidence_eq_one` | M3-I | FVM | accepted | Edge incidence is +1 exactly at the tail node. |
| `CFDLean.Assembly.incidence_eq_neg_one` | M3-I | FVM | accepted | Edge incidence is −1 exactly at the head node. |
| `CFDLean.Assembly.incidence_sum` | M3-I | FVM | accepted | The incidences of an edge sum to zero over all nodes. |
| `CFDLean.Assembly.incidence_smul` | M3-I | FVM | accepted | Incidence times a vector is the vector at the tail minus the vector at the head. |
| `CFDLean.Assembly.residual_outgoing` | M3-I | FVM | accepted | The assembled residual is outgoing tail transfers minus incoming head transfers plus owned boundary transfers. |
| `CFDLean.Assembly.global_balance` | M3-R | FVM | accepted | For arbitrary edge and boundary transfers the nodal residuals sum to the total boundary transfer. |
| `CFDLean.Assembly.residual_reverse` | M3-O | FVM | accepted | Reversing a set of edges and negating their transfers leaves every assembled residual unchanged. |
| `CFDLean.Assembly.residual_reindex` | M3-O | FVM | accepted | The assembled residual commutes with relabeling of nodes, edges and boundary pieces. |
| `CFDLean.Time.weighted_residual` | M5-L | FVM | accepted | Node-weighted residuals sum to step differences across edges times edge transfers plus owner-weighted boundary transfers. |
| `CFDLean.Num.WMesh.nW_row_sum` | MC-N.P1-2.3 | FEM + FVM | candidate | For any dual of the P1 operator the edge normals at a node sum to −β_i, and β_i = 0 at a closed vertex. |
| `CFDLean.Num.WMesh.sbp_defect` | MC-N.P2-6.1 | FEM | candidate | For any dual the P1 operator satisfies c + cᵀ = B + 2E with E symmetric with zero row sums, and c has zero row sums and column sums β. |
| `CFDLean.Num.Simplex.median_defect_iff` | MC-N.P2-6.2 | FEM + FVM | candidate | On a nondegenerate simplex all off-diagonal SBP defect terms vanish iff the dual weights are the median weights. |
| `CFDLean.Num.quadratic_edge_expansion` | MC-N.P2-7.1 | FVM | candidate | For a quadratic field the weighted edge-difference sum is its first-order part plus V times the dissipation tensor contracted with the Hessian. |
| `CFDLean.Num.dissTensor_loewner` | MC-N.P2-7.2 | FVM | candidate | The edge dissipation tensor with full normals dominates the edge-projected one in the Loewner order, with equality iff the normals are parallel to the edges. |
| `CFDLean.Num.WMesh.dissTensor_trace` | MC-N.P2-7.3 | FVM | candidate | Under uniform edge scaling the dissipation tensor is s·G/(4V), its projected trace is ds/2, and the trace is bounded by (d/2)σ_max h. |
| `CFDLean.Num.WMesh.closed_of_facetPaired` | MC-N.P1-5.0a | FEM | candidate | A facet pairing at a vertex makes it a closed vertex of the P1 operator (zero boundary-matrix row). |
| `CFDLean.Num.WMesh.conforming_boundary` | MC-N.P2-6.3 | FEM | candidate | On a conforming mesh β and the boundary matrix B are sums over boundary facets, and a vertex on no boundary facet is closed. |
| `CFDLean.Num.WMesh.facetBalanced_boundary` | MC-N.P3-11.1 | FEM | candidate | Conforming meshes are facet balanced, and on facet-balanced meshes β and B are boundary-facet sums with interior vertices closed. |
| `CFDLean.Num.edgeForm_boundary_split` | MC-N.P2-6.4 | FEM + FVM | candidate | For row sums 0 and column sums β the edge form plus ½(B F + diag β F) equals the Galerkin form c F. |
| `CFDLean.Num.WMesh.faceRule_beta_B` | MC-N.P2-8.4 | FEM + FVM | candidate | A boundary face quadrature rule with the stated moments reproduces β and the boundary matrix B on a conforming mesh. |
| `CFDLean.Num.WMesh.galerkin_identity` | MC-N.P1-4.1 | FEM | candidate | The w-weighted sum of Galerkin residuals is minus the cell-weighted Frobenius product of the P1 gradient of w and the element fluxes. |
| `CFDLean.Num.WMesh.fvRes_eq_galerkinRes` | MC-N.P1-5.5 | FEM + FVM | candidate | With dual facet vectors m_T(g_k − g_i) the finite-volume residual of element fluxes equals the Galerkin residual. |
| `CFDLean.Num.WMesh.closed_mean_galerkin` | MC-N.P2-6.7 | FEM + FVM | candidate | At a closed vertex the mean edge flux through the dual normals equals the Galerkin form Σ_k c_ik F_k. |
| `CFDLean.Num.ofMeshData_closed` | MC-N.P1-5.0b | FEM + FVM | candidate | In a conforming tetrahedral median-dual mesh a vertex on no boundary face is closed for the induced P1 operator. |
| `CFDLean.Num.ofMeshData_fv_galerkin` | MC-N.P1-5.7 | FEM + FVM | candidate | On a median-dual tetrahedral mesh the finite-volume residual over the dual facets equals the Galerkin residual. |
| `CFDLean.Scalar.FiniteVolume.fluxDifference_sum_zero` | B0-C | FVM | accepted | On a finite periodic grid the interface flux differences of any two-point flux sum to zero. |
| `CFDLean.Scalar.FiniteVolume.rhs_sum_zero` | B0-C | FVM | accepted | For dx ≠ 0 the periodic first-order finite-volume right-hand side of any two-point flux sums to zero. |
| `CFDLean.Scalar.FiniteVolume.incrementalUpdate_totalVariation_le` | B1-H | FVM | accepted | Harten lemma: an incremental-form update with C, D ≥ 0 and C + D ≤ 1 at every interface does not increase the periodic total variation. |
| `CFDLean.Scalar.FiniteVolume.incrementalUpdate_bounds` | B1-X | FVM | accepted | An incremental-form update with C_i, D_{i-1} ≥ 0 and C_i + D_{i-1} ≤ 1 keeps every lower and upper bound of the old state at cell i. |
| `CFDLean.Scalar.FiniteVolume.boundedStates_convex` | B2-B | FVM | accepted | The set of cell functions with m ≤ u_j ≤ M in every cell is convex. |
| `CFDLean.Scalar.FiniteVolume.totalVariation_convexOn` | B2-B | FVM | accepted | The periodic total variation is a convex functional on every convex set of states. |
| `CFDLean.Scalar.FiniteVolume.minmod_minmodBounded` | B3-L | FVM | accepted | The minmod limiter has the sign of both differences and is not larger than either in absolute value. |
| `CFDLean.Scalar.FiniteVolume.zero_minmodBounded` | B3-L | FVM | accepted | The zero limiter (first-order reconstruction) satisfies the limiter certificate. |
| `CFDLean.Scalar.FiniteVolume.musclRhs_zero` | B3-R | FVM | accepted | With the zero limiter the MUSCL right-hand side is the first-order flux-difference right-hand side. |
| `CFDLean.Scalar.FiniteVolume.musclRhs_sum_zero` | B3-R | FVM | accepted | The periodic MUSCL right-hand side sums to zero for every two-point flux and every limiter. |
| `CFDLean.Scalar.FiniteVolume.musclRhs_constant` | B3-R | FVM | accepted | The MUSCL right-hand side is zero on a constant state, for every flux and every limiter. |
| `CFDLean.Scalar.FiniteVolume.leftState_mem` | B3-R | FVM | accepted | With a limiter in the minmod region the reconstructed left state of an interface keeps the bounds m ≤ u ≤ M. |
| `CFDLean.Scalar.FiniteVolume.rightState_mem` | B3-R | FVM | accepted | With a limiter in the minmod region the reconstructed right state of an interface keeps the bounds m ≤ u ≤ M. |
| `CFDLean.Scalar.FiniteVolume.muscl_incremental` | B3-I | FVM | accepted | For a monotone flux that is Lipschitz on bounded states and a limiter in the minmod region, the MUSCL Forward Euler step is an incremental update with 0 ≤ C ≤ (dt/dx)(3/2)KR and 0 ≤ D ≤ (dt/dx)(3/2)KL. |
| `CFDLean.JST1.Proofs.p1_2_3` | P1-2.3 | FEM + FVM | candidate | For any dual of the P1 operator the edge normals at a node sum to −β_i, and β_i = 0 at a closed vertex. |
| `CFDLean.JST1.Proofs.p1_4_1` | P1-4.1 | FEM | candidate | The w-weighted sum of Galerkin residuals is minus the cell-weighted Frobenius product of the P1 gradient of w and the element fluxes. |
| `CFDLean.JST1.Proofs.p1_5_0a` | P1-5.0a | FEM | candidate | A facet pairing at a vertex makes it a closed vertex of the P1 operator (zero boundary-matrix row). |
| `CFDLean.JST1.Proofs.p1_5_0b` | P1-5.0b | FEM + FVM | candidate | In a conforming tetrahedral median-dual mesh a vertex on no boundary face is closed for the induced P1 operator. |
| `CFDLean.JST1.Proofs.p1_5_5` | P1-5.5 | FEM + FVM | candidate | With dual facet vectors m_T(g_k − g_i) the finite-volume residual of element fluxes equals the Galerkin residual. |
| `CFDLean.JST1.Proofs.p1_5_7` | P1-5.7 | FEM + FVM | candidate | On a median-dual tetrahedral mesh the finite-volume residual over the dual facets equals the Galerkin residual. |
| `CFDLean.JST1.Proofs.p1_5_8` | P1-5.8 | FEM + FVM | candidate | On a valid triangle mesh the finite-volume residual over the median-dual segments equals the Galerkin residual. |
| `CFDLean.JST1.Proofs.p2_6_1` | P2-6.1 | FEM | candidate | For any dual the P1 operator satisfies c + cᵀ = B + 2E with E symmetric with zero row sums, and c has zero row sums and column sums β. |
| `CFDLean.JST1.Proofs.p2_6_2` | P2-6.2 | FEM + FVM | candidate | On a nondegenerate simplex all off-diagonal SBP defect terms vanish iff the dual weights are the median weights. |
| `CFDLean.JST1.Proofs.p2_6_3` | P2-6.3 | FEM | candidate | On a conforming mesh β and the boundary matrix B are sums over boundary facets, and a vertex on no boundary facet is closed. |
| `CFDLean.JST1.Proofs.p2_6_4` | P2-6.4 | FEM + FVM | candidate | For row sums 0 and column sums β the edge form plus ½(B F + diag β F) equals the Galerkin form c F. |
| `CFDLean.JST1.Proofs.p2_6_7` | P2-6.7 | FEM + FVM | candidate | At a closed vertex the mean edge flux through the dual normals equals the Galerkin form Σ_k c_ik F_k. |
| `CFDLean.JST1.Proofs.p2_7_1` | P2-7.1 | FVM | candidate | For a quadratic field the weighted edge-difference sum is its first-order part plus V times the dissipation tensor contracted with the Hessian. |
| `CFDLean.JST1.Proofs.p2_7_2` | P2-7.2 | FVM | candidate | The edge dissipation tensor with full normals dominates the edge-projected one in the Loewner order, with equality iff the normals are parallel to the edges. |
| `CFDLean.JST1.Proofs.p2_7_3` | P2-7.3 | FVM | candidate | Under uniform edge scaling the dissipation tensor is s·G/(4V), its projected trace is ds/2, and the trace is bounded by (d/2)σ_max h. |
| `CFDLean.JST1.Proofs.p2_7_4` | P2-7.4 | FVM | candidate | The edge dissipation coefficients satisfy Σ λ̂_ik \|e_ik\| ≤ d σ_max \|Ω\| (ordered pairs). |
| `CFDLean.JST1.Proofs.p2_8_4` | P2-8.4 | FEM + FVM | candidate | A boundary face quadrature rule with the stated moments reproduces β and the boundary matrix B on a conforming mesh. |
| `CFDLean.JST1.Proofs.p3_11_1` | P3-11.1 | FEM | candidate | Conforming meshes are facet balanced, and on facet-balanced meshes β and B are boundary-facet sums with interior vertices closed. |
| `CFDLean.JST1.Proofs.p4_15_6` | P4-15.6 | FVM | candidate | Linear model of the fourth-difference operator with the wall-crossing edges cut: every complex eigenvalue is real and non-negative. |
| `CFDLean.JST1.Proofs.p4_16_1` | P4-16.1 | FEM + FVM | candidate | The P1 interpolant of nodal fluxes takes the nodal values, has derivative Σ_b g_b F_b, reproduces affine fluxes, and its divergence gives the mean flux at a closed vertex. |
| `CFDLean.JST1.Proofs.p6_21_3` | P6-21.3 | FEM + FVM | candidate | At a closed vertex the mean flux equals Σ_T ω_T ∫_T φ_i ∇·F_h with F_h the P1 interpolant (the Galerkin form, with a real integral). |
| `CFDLean.Scalar.FiniteVolume.limitedSlope_noLimiter` | B3b-U | FVM | accepted | With the factor 1 (no limiter) the limited slope is the unlimited central slope (a + b)/2. |
| `CFDLean.Scalar.FiniteVolume.minmodBounded_iff_slopeBounded_one` | B3b-C | FVM | accepted | The minmod-region certificate of B3 is the θ-bounded certificate with θ = 1. |
| `CFDLean.Scalar.FiniteVolume.SlopeBounded.mono` | B3b-C | FVM | accepted | A θ-bounded slope function is θ'-bounded for every θ' ≥ θ. |
| `CFDLean.Scalar.FiniteVolume.SlopeBounded.nonneg` | B3b-C | FVM | accepted | A θ-bounded slope function exists only for θ ≥ 0. |
| `CFDLean.Scalar.FiniteVolume.not_slopeBounded_centralSlope` | B3b-C | FVM | accepted | The unlimited central slope is not θ-bounded for any θ. |
| `CFDLean.Scalar.FiniteVolume.limitedSlope_minmodFactor` | B3b-L | FVM | accepted | The minmod factor times the central slope is the classical minmod limited slope. |
| `CFDLean.Scalar.FiniteVolume.limitedSlope_mcFactor` | B3b-L | FVM | accepted | The MC factor times the central slope is the classical MC limited slope. |
| `CFDLean.Scalar.FiniteVolume.limitedSlope_superbeeFactor` | B3b-L | FVM | accepted | The superbee factor times the central slope is the classical superbee limited slope. |
| `CFDLean.Scalar.FiniteVolume.limitedSlope_vanLeerFactor` | B3b-L | FVM | accepted | The van Leer factor times the central slope is the classical van Leer limited slope. |
| `CFDLean.Scalar.FiniteVolume.limitedSlope_vanAlbadaFactor` | B3b-L | FVM | accepted | The van Albada factor times the central slope is the classical van Albada limited slope. |
| `CFDLean.Scalar.FiniteVolume.minmodFactor_mem` | B3b-L | FVM | accepted | The minmod limiter factor is between 0 and 1. |
| `CFDLean.Scalar.FiniteVolume.mcFactor_mem` | B3b-L | FVM | accepted | The MC limiter factor is between 0 and 1. |
| `CFDLean.Scalar.FiniteVolume.superbeeFactor_mem` | B3b-L | FVM | accepted | The superbee limiter factor is between 0 and 4/3. |
| `CFDLean.Scalar.FiniteVolume.vanLeerFactor_mem` | B3b-L | FVM | accepted | The van Leer limiter factor is between 0 and 1. |
| `CFDLean.Scalar.FiniteVolume.vanAlbadaFactor_mem` | B3b-L | FVM | accepted | The van Albada limiter factor is between 0 and 1. |
| `CFDLean.Scalar.FiniteVolume.minmodFactor_comm` | B3b-L | FVM | accepted | The minmod limiter factor is symmetric in the two differences. |
| `CFDLean.Scalar.FiniteVolume.mcFactor_comm` | B3b-L | FVM | accepted | The MC limiter factor is symmetric in the two differences. |
| `CFDLean.Scalar.FiniteVolume.superbeeFactor_comm` | B3b-L | FVM | accepted | The superbee limiter factor is symmetric in the two differences. |
| `CFDLean.Scalar.FiniteVolume.vanLeerFactor_comm` | B3b-L | FVM | accepted | The van Leer limiter factor is symmetric in the two differences. |
| `CFDLean.Scalar.FiniteVolume.vanAlbadaFactor_comm` | B3b-L | FVM | accepted | The van Albada limiter factor is symmetric in the two differences. |
| `CFDLean.Scalar.FiniteVolume.slopeBounded_minmodFactor` | B3b-L | FVM | accepted | The minmod limited slope is θ-bounded with θ = 1. |
| `CFDLean.Scalar.FiniteVolume.slopeBounded_mcFactor` | B3b-L | FVM | accepted | The MC limited slope is θ-bounded with θ = 2. |
| `CFDLean.Scalar.FiniteVolume.slopeBounded_superbeeFactor` | B3b-L | FVM | accepted | The superbee limited slope is θ-bounded with θ = 2. |
| `CFDLean.Scalar.FiniteVolume.slopeBounded_vanLeerFactor` | B3b-L | FVM | accepted | The van Leer limited slope is θ-bounded with θ = 2. |
| `CFDLean.Scalar.FiniteVolume.slopeBounded_vanAlbadaFactor` | B3b-L | FVM | accepted | The van Albada limited slope is θ-bounded with θ = 5/4. |
| `CFDLean.Scalar.FiniteVolume.muscl_incremental_bounded` | B3b-I | FVM | accepted | For a θ-bounded slope with θ ≤ 2 and a monotone flux that is Lipschitz on bounded states, the MUSCL Forward Euler step is an incremental update with 0 ≤ C ≤ (dt/dx)(1 + θ/2)KR and 0 ≤ D ≤ (dt/dx)(1 + θ/2)KL. |
| `CFDLean.FV1D.Nonuniform.leftState_affine` | FVN-A | FVM | accepted | Local affine reconstruction exactness: if both differences next to cell i are the centroid distance times β and lim d d = d, the left state at face i is U i + (w i/2) β. |
| `CFDLean.FV1D.Nonuniform.rightState_prev_affine` | FVN-A | FVM | accepted | Local affine reconstruction exactness: under the same hypotheses the right state at face prev i is U i − (w i/2) β. |
| `CFDLean.FV1D.Nonuniform.leftState_mem` | FVN-R | FVM | accepted | For a θ-bounded slope and mesh ratio θ the rescaled MUSCL left state of every face keeps the bounds m ≤ u ≤ M. |
| `CFDLean.FV1D.Nonuniform.rightState_mem` | FVN-R | FVM | accepted | For a θ-bounded slope and mesh ratio θ the rescaled MUSCL right state of every face keeps the bounds m ≤ u ≤ M. |
| `CFDLean.Burgers.Nonuniform.meshRatio_needed` | FVN-R | FVM | accepted | Exact example on widths (1, 3, 1, 1): the mesh ratio holds for θ = 5/4, fails for θ = 2, and the van Leer, MC, superbee and unlimited left states leave [0, 6/5]. |
| `CFDLean.FV1D.Reconstruction.step_weighted_sum` | U-C | FVM | accepted | The width-weighted update sum is conserved for any oriented reconstruction. |
| `CFDLean.FV1D.Reconstruction.step_constant` | U-C | FVM | accepted | Constant-preserving traces give a constant-preserving update. |
| `CFDLean.FV1D.Reconstruction.muscl_step` | U-M | FVM | accepted | The MUSCL reconstruction adapter gives the existing graded MUSCL step. |
| `CFDLean.FV1D.Reconstruction.Weno.weight_pos` | U-W | FVM | accepted | Positive regularization and ideal weight give a positive nonlinear weight. |
| `CFDLean.FV1D.Reconstruction.Weno.edge_quadratic` | U-W | FVM | accepted | Uniform WENO reproduces a quadratic from its cell averages. |
| `CFDLean.FV1D.Reconstruction.wenoJS5_constants` | U-W | FVM | accepted | Both oriented uniform WENO traces preserve constants. |
| `CFDLean.FV1D.Reconstruction.ideal_positive` | G-P | FVM | accepted | The three ideal weights are positive on positive cell widths. |
| `CFDLean.FV1D.Reconstruction.gradedWeno_constants` | G-P | FVM | accepted | Graded WENO preserves constant face traces in both orientations. |
| `CFDLean.FV1D.Reconstruction.edge_quadratic_graded` | G-P | FVM | accepted | Graded WENO exactly reconstructs a quadratic from its interval averages. |
| `CFDLean.FV1D.Reconstruction.edge_uniform` | G-P | FVM | accepted | Equal widths recover the uniform WENO reconstruction. |
| `CFDLean.GradedWeno.ideal_cubic_quartic` | G-I | FVM | accepted | The linear ideal weights reproduce cubic and quartic moments on positive widths. |
| `CFDLean.FixedMesh.global_balance` | MD-C | FVM | accepted | The sum of cell residuals equals the realized outward boundary transfer in an additive commutative group. |
| `CFDLean.FixedMesh.constant_defect` | MD-K | FVM | accepted | Compatible interior and boundary transfers at a constant state map the cell area-vector defect to the cell residual. |
| `CFDLean.FixedMesh.constant_residual` | MD-K | FVM | accepted | Geometric closure and compatible constant-state transfers give a zero cell residual. |
| `CFDLean.FixedMesh.residual_reindex` | FG-R | FVM | accepted | An independent relabeling of cells and both face sets preserves every cell residual. |
| `CFDLean.FixedMesh.Reconstruction.gradient_constant` | LR-K | FVM | accepted | The constant field recovers a zero gradient. |
| `CFDLean.FixedMesh.Reconstruction.constant_traces` | LR-K | FVM | accepted | Constant data give constant interior and boundary traces. |
| `CFDLean.FixedMesh.Reconstruction.gradient_affine` | LR-A | FVM | accepted | A nonsingular two-direction stencil recovers the gradient of affine samples. |
| `CFDLean.FixedMesh.Reconstruction.evaluate_affine` | LR-A | FVM | accepted | The affine gradient and cell value recover the affine field at the evaluation point. |
| `CFDLean.FixedMesh.Reconstruction.affine_interiorTrace` | LR-A | FVM | accepted | Affine interior traces need valid stencils only at the tail and head. |
| `CFDLean.FixedMesh.Reconstruction.affine_boundaryTrace` | LR-A | FVM | accepted | The affine boundary trace needs a valid stencil only at the owner. |
| `CFDLean.FixedMesh.Reconstruction.affine_traces` | LR-A | FVM | accepted | Both ordered interior traces and each boundary owner trace reproduce the affine value. |
| `CFDLean.FixedMesh.Reconstruction.trace_ownership` | LR-O | FVM | accepted | The ordered interior and outward boundary traces read the accepted endpoints and owner. |
| `CFDLean.FixedMesh.Reconstruction.interiorTraces_reverse` | LR-O | FVM | accepted | Reversing an interior face swaps the two scalar traces. |
| `CFDLean.FixedMesh.Reconstruction.stencil_data_reindex` | LR-R | FVM | accepted | Both displacement equations retain the same vector and scalar differences after relabeling. |
| `CFDLean.FixedMesh.Reconstruction.determinant_reindex` | LR-R | FVM | accepted | Transported stencils have identical centroid determinants. |
| `CFDLean.FixedMesh.Reconstruction.validStencil_reindex` | LR-R | FVM | accepted | Local stencil non-singularity is invariant under cell relabeling. |
| `CFDLean.FixedMesh.Reconstruction.gradient_reindex` | LR-R | FVM | accepted | The recovered scalar gradient is invariant under coherent cell and stencil relabeling. |
| `CFDLean.FixedMesh.Reconstruction.evaluate_reindex` | LR-R | FVM | accepted | Relabeled evaluation agrees at the same physical point. |
| `CFDLean.FixedMesh.Reconstruction.interiorTraces_reindex` | LR-R | FVM | accepted | Independent cell and face relabelings preserve ordered interior traces. |
| `CFDLean.FixedMesh.Reconstruction.boundaryTrace_reindex` | LR-R | FVM | accepted | Independent cell and boundary relabelings preserve the boundary owner trace. |
| `CFDLean.FixedMesh.Reconstruction.evaluate_zero` | LR-Z | FVM | accepted | Evaluation with zero gradient gives the cell value. |
| `CFDLean.FixedMesh.Reconstruction.interiorTraces_zero` | LR-Z | FVM | accepted | Two zero gradients give the ordered piecewise-constant traces. |
| `CFDLean.FixedMesh.Reconstruction.boundaryTrace_zero` | LR-Z | FVM | accepted | Zero gradient gives the boundary owner value. |
| `CFDLean.FixedMesh.Reconstruction.gradientOf_zero` | LR-A1-K | FVM | accepted | The factored displacement solve returns zero for zero differences. |
| `CFDLean.FixedMesh.Reconstruction.gradientAt_constant` | LR-A1-K | FVM | accepted | Constant samples recover a zero gradient at any valid stencil. |
| `CFDLean.FixedMesh.Reconstruction.interiorTracesAt_constant` | LR-A1-K | FVM | accepted | Recovered constant interior traces use only the endpoint stencils. |
| `CFDLean.FixedMesh.Reconstruction.boundaryTraceAt_constant` | LR-A1-K | FVM | accepted | The recovered constant owner trace uses only the owner stencil. |
| `CFDLean.FixedMesh.Reconstruction.traceAt_ownership` | LR-A1-O | FVM | accepted | Each trace uses its incident cell and supplied offset. |
| `CFDLean.FixedMesh.Reconstruction.interiorTracesAt_reverse` | LR-A1-O | FVM | accepted | Reversing incidence and swapping offsets swaps the ordered traces. |
| `CFDLean.FixedMesh.Reconstruction.stencilAt_reindex` | LR-A1-R | FVM | accepted | Relabeling preserves both ordered stencil equations and the determinant. |
| `CFDLean.FixedMesh.Reconstruction.validStencilAt_reindex` | LR-A1-R | FVM | accepted | Relabeling transports the determinant validity certificate. |
| `CFDLean.FixedMesh.Reconstruction.gradientAt_reindex` | LR-A1-R | FVM | accepted | Relabeling preserves the gradient recovered from the transported stencil. |
| `CFDLean.FixedMesh.Reconstruction.interiorTracesAt_reindex` | LR-A1-R | FVM | accepted | Relabeling preserves both ordered interior traces. |
| `CFDLean.FixedMesh.Reconstruction.boundaryTraceAt_reindex` | LR-A1-R | FVM | accepted | Relabeling preserves the outward owner trace. |
| `CFDLean.FixedMesh.Reconstruction.evaluateAt_zero` | LR-A1-Z | FVM | accepted | A zero gradient gives the cell mean at any offset. |
| `CFDLean.FixedMesh.Reconstruction.interiorTracesAt_zero` | LR-A1-Z | FVM | accepted | Zero gradients give the ordered pair of incident cell means. |
| `CFDLean.FixedMesh.Reconstruction.boundaryTraceAt_zero` | LR-A1-Z | FVM | accepted | A zero owner gradient gives the boundary owner's cell mean. |
| `CFDLean.Exec.FV.Contracts.Entropy.Cartesian.firstOrMuscl_repeatRow_advance` | MD64-B | FVM | accepted | Row-repeated first-order and directional MUSCL advances reduce to the corresponding line update. |
| `CFDLean.Exec.FV.Contracts.Entropy.Cartesian.weno_repeatRow_advance` | MD64-B | FVM | accepted | Constant transverse data reduce Cartesian WENO to the shared line transfer with exact face quadrature. |

## Entropy framework (62)

| Theorem | ID | Methods | Status | Summary |
|---|---|---|---|---|
| `CFDLean.Num.antisymmetric_pairFlux` | MC-N.P1-2.1 | FVM | candidate | Antisymmetric pair fluxes are globally conservative, and their entropy production is half the sum of entropy-variable jumps times the fluxes. |
| `CFDLean.Num.entropyConservative_production` | MC-N.P1-2.2 | FVM | candidate | An entropy-conservative central pair flux produces only the boundary term Σ ψ_i·β_i. |
| `CFDLean.Num.WMesh.standardClosure_entropy` | MC-N.P2-6.5 | FVM | candidate | The standard boundary closure on a conforming mesh produces the lumped facet entropy flux plus a per-facet jump defect. |
| `CFDLean.Num.quadratureClosure_entropy` | MC-N.P2-8.1 | FVM | candidate | The quadrature boundary closure has an exact boundary entropy identity and conserves Σ_i b_i = Σ_q F*_q. |
| `CFDLean.Num.pair_production_integral` | MC-N.P3-13.1 | method-free | candidate | The pair entropy production is exactly the path integral of the derivative along the straight segment in entropy variables, with no remainder. |
| `CFDLean.JST1.Proofs.p1_1_5` | P1-1.5 | method-free | candidate | The second-difference flux λε2(ũ_i − ũ_k) produces at most −λ_γ ε2 λ [w]·[u] ≤ 0. |
| `CFDLean.JST1.Proofs.p1_2_1` | P1-2.1 | FVM | candidate | Antisymmetric pair fluxes are globally conservative, and their entropy production is half the sum of entropy-variable jumps times the fluxes. |
| `CFDLean.JST1.Proofs.p1_2_2` | P1-2.2 | FVM | candidate | An entropy-conservative central pair flux produces only the boundary term Σ ψ_i·β_i. |
| `CFDLean.JST1.Proofs.p2_6_5` | P2-6.5 | FVM | candidate | The standard boundary closure on a conforming mesh produces the lumped facet entropy flux plus a per-facet jump defect. |
| `CFDLean.JST1.Proofs.p2_6_6` | P2-6.6 | FVM | candidate | At a slip wall with the pressure flux the boundary closure defect [w]·[F*] takes both signs on admissible states. |
| `CFDLean.JST1.Proofs.p2_8_1` | P2-8.1 | FVM | candidate | The quadrature boundary closure has an exact boundary entropy identity and conserves Σ_i b_i = Σ_q F*_q. |
| `CFDLean.JST1.Proofs.p2_8_5` | P2-8.5 | FVM | candidate | At a slip wall with the pressure flux the boundary point term ψ̃·N − w̃·F* vanishes for every admissible state. |
| `CFDLean.JST1.Proofs.p2_8_6` | P2-8.6 | FVM | candidate | An entropy-stable far-field flux bounds the point term by the ghost entropy flux; Ismail-Roe with Rusanov dissipation λ ≥ 0 is such a flux. |
| `CFDLean.JST1.Proofs.p2_10_2` | P2-10.2 | FVM | candidate | v^η is the gradient of η0, v^η·R = w(û)·(R_ρ, R_m, R_E − R_k), and the exact semi-discrete entropy rate follows. |
| `CFDLean.JST1.Proofs.p3_13_1` | P3-13.1 | method-free | candidate | The pair entropy production is exactly the path integral of the derivative along the straight segment in entropy variables, with no remainder. |
| `CFDLean.JST1.Proofs.p3_13_2` | P3-13.2 | method-free | candidate | For Euler with \|v·E\| < c\|E\| the pair term production takes both signs for arbitrarily small admissible jumps. |
| `CFDLean.JST1.Proofs.p3_14_2` | P3-14.2 | FVM | candidate | With slip and no-slip wall points and entropy-stable far-field points the boundary term B is at most the sum of ghost entropy fluxes. |
| `CFDLean.Scalar.EntropyConservative.entropyStable` | B4-C | method-free | accepted | An entropy-conservative two-point flux is entropy stable. |
| `CFDLean.Scalar.FiniteVolume.entropyFlux_constant` | B4-Q | FVM | accepted | On equal states the numerical entropy flux of a consistent flux is v f − ψ. |
| `CFDLean.Scalar.FiniteVolume.cell_entropy_identity` | B4-I | FVM | accepted | Cell entropy identity: v_i L_i + (Q_i − Q_{i−1})/dx is the sum of the two interface entropy defects over 2 dx. |
| `CFDLean.Scalar.FiniteVolume.cell_entropy_inequality` | B4-I | FVM | accepted | For an entropy-stable flux and dx > 0: v_i L_i ≤ −(Q_i − Q_{i−1})/dx in every cell. |
| `CFDLean.Scalar.FiniteVolume.cell_entropy_equality` | B4-I | FVM | accepted | For an entropy-conservative flux: v_i L_i = −(Q_i − Q_{i−1})/dx in every cell. |
| `CFDLean.Scalar.FiniteVolume.entropy_production_nonpos` | B4-G | FVM | accepted | For an entropy-stable flux and dx > 0 the total entropy production Σ v_i L_i on a periodic grid is nonpositive. |
| `CFDLean.Scalar.FiniteVolume.entropy_production_zero` | B4-G | FVM | accepted | For an entropy-conservative flux the total entropy production on a periodic grid is zero. |
| `CFDLean.Burgers.entropyPotential_eq` | B4-B | method-free | accepted | For Burgers and the square entropy the potential u³/6 is v f − q with v = u, f = u²/2, q = u³/3. |
| `CFDLean.Burgers.EntropyConservativeFlux.consistent` | B4-B | FVM | accepted | The flux (a² + ab + b²)/6 is consistent with the Burgers flux. |
| `CFDLean.Burgers.EntropyConservativeFlux.entropyConservative` | B4-B | FVM | accepted | The flux (a² + ab + b²)/6 is entropy conservative for the square entropy of Burgers. |
| `CFDLean.Burgers.Rusanov.eval_eq_entropyConservative_sub` | B4-B | FVM | accepted | The Burgers Rusanov flux is the entropy-conservative flux minus (α/2 − (b − a)/12)(b − a). |
| `CFDLean.Burgers.Rusanov.entropyStable` | B4-B | FVM | accepted | The Burgers Rusanov flux is entropy stable for the square entropy. |
| `CFDLean.Burgers.Rusanov.cell_entropy_inequality` | B4-S | FVM | accepted | Cell entropy inequality of the Burgers Rusanov operator for the square entropy, dx > 0. |
| `CFDLean.Burgers.Rusanov.energy_production_nonpos` | B4-S | FVM | accepted | The Burgers Rusanov operator does not produce energy: Σ u_i L_i(u) ≤ 0 for dx > 0. |
| `CFDLean.JST1.Proofs.p4_15_5` | P4-15.5 | FVM | candidate | Linear wall-normal profile on a geometric mesh: L_k − L_s = (r−1)(ũ_k − ũ_s), and the fourth-difference wall flux produces ε4(r−1)λ[w]·[ũ] ≥ 0. |
| `CFDLean.Exec.FV.Contracts.Entropy.firstOrder_cell_entropy` | C5-FE | FVM | accepted | The exact first-order periodic Burgers step obeys the local B4 entropy balance under the cell CFL. |
| `CFDLean.Exec.FV.Contracts.Entropy.firstOrder_total_entropy` | C5-FE | FVM | accepted | The first-order periodic Burgers step dissipates total quadratic entropy under the CFL and preserves mass. |
| `CFDLean.Exec.FV.Contracts.Entropy.ssprk2_cell_entropy` | C5-SSP | FVM | accepted | The shared SSPRK2 output obeys its local balance with both first-order FE inputs checked. |
| `CFDLean.Exec.FV.Contracts.Entropy.ssprk3_cell_entropy` | C5-SSP | FVM | accepted | The shared SSPRK3 output obeys its local balance with all three first-order FE inputs checked. |
| `CFDLean.Exec.FV.Contracts.Entropy.ssprk_total_entropy` | C5-SSP | FVM | accepted | Under the CFL on each FE input the first-order schedule dissipates total entropy and preserves mass. |
| `CFDLean.Scalar.FiniteVolume.candidate_entropy` | C5-HO | FVM | accepted | The exact conservative periodic candidate dissipates entropy under the flux criterion. |
| `CFDLean.Exec.FV.Contracts.Entropy.checked_step_sound` | C5-HO | FVM | accepted | A successful exact-real high-order Euler callback dissipates total entropy and preserves mass with its selected flux. |
| `CFDLean.Exec.FV.Contracts.Entropy.checked_schedule_sound` | C5-HO | FVM | accepted | A successful exact-real high-order tableau callback dissipates total entropy and preserves mass at the step output. |
| `CFDLean.Exec.FV.Contracts.Entropy.checked_rat_step_sound` | C5-HO | FVM | accepted | A successful exact-rational high-order Euler callback dissipates total entropy and preserves mass under the real embedding. |
| `CFDLean.Exec.FV.Contracts.Entropy.checked_rat_schedule_sound` | C5-HO | FVM | accepted | A successful exact-rational high-order tableau callback dissipates total entropy and preserves mass at the step output under the real embedding. |
| `CFDLean.Scalar.FiniteVolume.ClosedMesh.candidate_entropy_change` | MD64-B | FVM | accepted | The difference in quadratic entropy equals the weighted face production and the squared candidate increment. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.physicalEulerEntropy_convex` | MD64-E-ENT | method-free | accepted | Physical entropy is convex on the admissible conservative Euler 2D states. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.physicalEulerLineEntropy_convex` | MD64-E-ENT | method-free | accepted | Physical entropy is convex on the admissible conservative Euler line states. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.eulerContact_faceEntropy` | MD64-E-ENT | method-free | accepted | An exact Euler contact satisfies the Rusanov face-entropy inequality under the stated speed bound. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.eulerContact_strict_entropy` | MD64-E-ENT | method-free | accepted | Physical entropy is strictly convex along the positive-density constant-pressure contact family. |
| `CFDLean.Exec.FV.Contracts.EulerFace.verifyFace_sound` | F7-PHI | FVM | candidate | Verified outward bar and defect bounds imply the Rusanov face condition. |
| `CFDLean.Exec.FV.Contracts.EulerFace.reciprocalFeasible_prefix` | F7-GREEDY | FVM | candidate | Convexity gives the feasible reciprocal prefix. |
| `CFDLean.Exec.FV.Contracts.EulerFace.phi_reverse` | F7-GREEDY | FVM | candidate | Exchanging endpoints and reversing the normal preserves the defect. |
| `CFDLean.Exec.FV.Contracts.EulerFace.positiveDefectCheck_sound` | F7-PHI | FVM | candidate | A positive outward lower bound refutes the real Rusanov face condition. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.rusanovBar_implies_tadmor` | F8-ENTROPY | FVM | candidate | The Rusanov bar-state entropy condition implies the area-vector Tadmor inequality. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.physicalFE_entropy_budget` | F8-ENTROPY | FVM | candidate | The signed FE entropy change equals the Bregman time remainder minus the timestep-scaled interior dissipation. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.physicalSSP_entropy_budget` | F8-ENTROPY | FVM | candidate | The SSPRK3 entropy bound composes three signed FE budgets through convexity. |
| `F8Driver.verifyBoundaryRun_sound` | F8-ENTROPY | FVM | candidate | A replay match binds the encoding to the complete regenerated report. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.referenceForward_entropy` | F8-ENTROPY | FVM | candidate | The checked stage geometry, face witnesses and states instantiate the real FE entropy balance. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.exactEntropy_sound` | F8-ENTROPY | FVM | candidate | The final outward interval encloses total Euler entropy on the decoded geometry and state. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.referenceFE_budgetUpper_sound` | F8-ENTROPY | FVM | candidate | The specific rational upper bound emitted for the checked FE stage dominates its signed entropy balance. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionAllowance_nonneg` | F9-BLEND-RECON-BUDGET | FVM | candidate | Positive reconstruction weights and the Euler supporting tangent give a nonnegative entropy allowance. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionAllowance_eq_gap_sub_moment` | F9-BLEND-RECON-BUDGET | FVM | candidate | With normalized weights the reconstruction allowance equals the entropy gap minus the signed moment correction. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionBlend_signed_budget` | F9-BLEND-RECON-FE | FVM | candidate | The sum of the checked local budgets cancels interior entropy transfers and retains the signed boundary term. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionBlend_convex_trial` | F9-BLEND-RECON-FE | FVM | candidate | Admissible endpoints and an affine signed charge yield a convex exact-real cell constraint. |

## Physics models (104)

| Theorem | ID | Methods | Status | Summary |
|---|---|---|---|---|
| `CFDLean.pressure_toConservative` | M1-1 | method-free | accepted | For γ ≠ 1 and ρ ≠ 0 the pressure of a converted primitive state is its prescribed pressure. |
| `CFDLean.primitive_roundTrip` | M1-1 | method-free | accepted | For γ ≠ 1 and ρ ≠ 0 converting a primitive state to conservative and back returns it. |
| `CFDLean.conservative_roundTrip` | M1-2 | method-free | accepted | For γ ≠ 1 and ρ ≠ 0 converting a conservative state to primitive and back returns it. |
| `CFDLean.primitive_admissible_toConservative` | M1-3 | method-free | accepted | For γ > 1 an admissible primitive state converts to an admissible conservative state. |
| `CFDLean.conservative_admissible_toPrimitive` | M1-3 | method-free | accepted | An admissible conservative state converts to an admissible primitive state. |
| `CFDLean.admissible_iff_internalEnergy_pos` | M1-4 | method-free | accepted | For γ > 1 a conservative state is admissible iff ρ > 0 and its energy exceeds the kinetic energy Q(m)/(2ρ). |
| `CFDLean.admissible_exists` | M1-5 | method-free | accepted | For γ > 1 the admissible conservative domain is nonempty in every dimension. |
| `CFDLean.physicalFlux_add` | M1-6 | method-free | accepted | The physical Euler flux is additive in the oriented area vector. |
| `CFDLean.physicalFlux_mul` | M1-6 | method-free | accepted | The physical Euler flux scales linearly with the oriented area vector. |
| `CFDLean.physicalFlux_reverse` | M1-6 | method-free | accepted | Reversing the oriented area vector negates the physical Euler flux. |
| `CFDLean.physicalFlux_zero` | M1-6 | method-free | accepted | The physical Euler flux through a zero area vector is zero. |
| `CFDLean.PhysicalJacobian.hasFDerivAt_coordinateFlux` | M2-J | method-free | accepted | For nonzero density the explicit physical Jacobian is the Fréchet derivative of the fixed-normal Euler flux in state coordinates. |
| `CFDLean.PhysicalJacobian.isOpen_admissible` | M2-J | method-free | accepted | The admissible set is open in state coordinates. |
| `CFDLean.PhysicalJacobian.hasFDerivAt_integratedFlux` | M2-J | method-free | accepted | For nonzero density and area the derivative of the area-integrated flux is the area times the Jacobian at the unit normal. |
| `CFDLean.PhysicalJacobian.jacobian_action` | M2-J | method-free | accepted | The physical Jacobian applied to a perturbation is given by the explicit formula in velocity, normal speed, pressure perturbation and total enthalpy. |
| `CFDLean.PhysicalJacobian.hasFDerivAt_zeroArea` | M2-J | method-free | accepted | The flux through a zero area vector has zero derivative at every state. |
| `CFDLean.Roe.root_pos` | M2-A | method-free | accepted | The square-root density used by the Roe average is positive for positive density. |
| `CFDLean.Roe.root_sum_pos` | M2-A | method-free | accepted | The sum of the two square-root densities is positive for positive densities. |
| `CFDLean.Roe.weight_pos` | M2-A | method-free | accepted | Each Roe averaging weight is positive for positive densities. |
| `CFDLean.Roe.weight_lt_one` | M2-A | method-free | accepted | Each Roe averaging weight is smaller than one for positive densities. |
| `CFDLean.Roe.weight_sum` | M2-A | method-free | accepted | The two Roe averaging weights sum to one. |
| `CFDLean.Roe.averages_swap` | M2-A | method-free | accepted | The Roe-averaged velocity, enthalpy and sound-speed square are symmetric in the two states. |
| `CFDLean.Roe.variance_identity` | M2-A | method-free | accepted | The averaged sound-speed square is the weighted mean of the endpoint sound-speed squares plus a velocity-jump variance term. |
| `CFDLean.Roe.soundSquare_pos` | M2-A | method-free | accepted | For γ > 1 and admissible states the averaged sound-speed square is positive. |
| `CFDLean.Roe.soundSpeed_pos` | M2-A | method-free | accepted | For γ > 1 and admissible states the averaged sound speed is positive. |
| `CFDLean.Roe.soundSpeed_sq` | M2-A | method-free | accepted | For γ > 1 and admissible states the averaged sound speed squares to the averaged sound-speed square. |
| `CFDLean.Roe.parameter_state` | M2-R | method-free | accepted | The state recovered from Roe's parameter vector is the original state. |
| `CFDLean.Roe.parameter_flux` | M2-R | method-free | accepted | The flux recovered from Roe's parameter vector is the physical coordinate flux. |
| `CFDLean.Roe.hasFDerivAt_parameterState` | M2-R | method-free | accepted | B is the Fréchet derivative of the parameter-to-state map. |
| `CFDLean.Roe.hasFDerivAt_parameterFlux` | M2-R | method-free | accepted | C is the Fréchet derivative of the parameter-to-flux map. |
| `CFDLean.Roe.state_midpoint_jump` | M2-R | method-free | accepted | The state jump is B at the parameter midpoint applied to the parameter jump. |
| `CFDLean.Roe.flux_midpoint_jump` | M2-R | method-free | accepted | The flux jump is C at the parameter midpoint applied to the parameter jump. |
| `CFDLean.Roe.midpoint_pos` | M2-R | method-free | accepted | The parameter midpoint of two positive-density states has positive first component. |
| `CFDLean.Roe.B_bijective` | M2-R | method-free | accepted | B is bijective for γ ≠ 0 and nonzero first parameter component. |
| `CFDLean.Roe.inverseB_B` | M2-R | method-free | accepted | The explicit inverse of B is a left inverse. |
| `CFDLean.Roe.B_inverseB` | M2-R | method-free | accepted | The explicit inverse of B is a right inverse. |
| `CFDLean.Roe.operator_B` | M2-R | method-free | accepted | The Roe operator at the parameter velocity and enthalpy composed with B equals C. |
| `CFDLean.Roe.roeMatrix_B` | M2-R | method-free | accepted | The Roe matrix composed with B at the parameter midpoint equals C at the midpoint. |
| `CFDLean.Roe.roeMatrix_CB_inverse` | M2-R | method-free | accepted | For admissible states the Roe matrix is C composed with the inverse of B at the parameter midpoint. |
| `CFDLean.Roe.secant_identity` | M2-R | method-free | accepted | For admissible states the Roe matrix maps the state jump to the flux jump (Roe property U). |
| `CFDLean.Roe.integrated_secant` | M2-R | method-free | accepted | For admissible states and nonzero area the area-scaled Roe matrix at the unit normal maps the state jump to the integrated flux jump. |
| `CFDLean.Roe.roeMatrix_continuousOn` | M2-L | method-free | accepted | The Roe matrix is jointly continuous on pairs of admissible states. |
| `CFDLean.Roe.roeMatrix_diagonal` | M2-L | method-free | accepted | At two equal positive-density states the Roe matrix is the physical Jacobian. |
| `CFDLean.Roe.hasFDerivAt_diagonal` | M2-L | method-free | accepted | At an admissible state the equal-state Roe matrix is the derivative of the physical flux. |
| `CFDLean.Roe.roeMatrix_equal_state_limit` | M2-L | method-free | accepted | The Roe matrix tends to the physical Jacobian as both states tend to the same admissible state. |
| `CFDLean.Roe.Spectral.sound_parameters` | M2-E | method-free | accepted | For admissible states the averaged sound speed is positive and its square is (γ−1)(H̄ − Q(ū)/2). |
| `CFDLean.Roe.Spectral.roe_cubic` | M2-E | method-free | accepted | The shifted Roe matrix satisfies the cubic identity (Ã − q̄)³ = c̄²(Ã − q̄) for a unit normal. |
| `CFDLean.Roe.Spectral.roe_eigenvectors` | M2-E | method-free | accepted | The acoustic, contact and shear vectors are eigenvectors of the Roe matrix with speeds q̄ ∓ c̄ and q̄. |
| `CFDLean.Roe.Spectral.roe_projector_algebra` | M2-E | method-free | accepted | The three Roe spectral projectors are idempotent and have zero mutual products. |
| `CFDLean.Roe.Spectral.roe_projector_sum` | M2-E | method-free | accepted | The three Roe spectral projectors sum to the identity. |
| `CFDLean.Roe.Spectral.roe_projector_ranges` | M2-E | method-free | accepted | Each Roe projector's range is the eigenspace of its wave speed. |
| `CFDLean.Roe.Spectral.roe_dimensions` | M2-E | method-free | accepted | The Roe eigenspaces have dimensions 1, 3 and 1. |
| `CFDLean.Roe.Spectral.roe_projector_ranks` | M2-E | method-free | accepted | The Roe projectors have ranks 1, 3 and 1. |
| `CFDLean.Roe.Spectral.roe_complete_basis` | M2-E | method-free | accepted | The Roe matrix has a complete basis of five eigenvectors. |
| `CFDLean.Roe.Spectral.roe_spectral_decomposition` | M2-E | method-free | accepted | The Roe matrix is the speed-weighted sum of its three spectral projectors. |
| `CFDLean.Roe.Spectral.roe_convective_tangent_span` | M2-E | method-free | accepted | The contact vector and the shear vectors of any tangent basis span the convective eigenspace. |
| `CFDLean.Roe.Spectral.tangent_dimension` | M2-E | method-free | accepted | The plane tangent to a unit normal has dimension 2. |
| `CFDLean.Roe.Spectral.exists_tangent_basis` | M2-E | method-free | accepted | The plane tangent to a unit normal has a basis. |
| `CFDLean.Roe.Spectral.roe_absolute_basis` | M2-D | method-free | accepted | The Roe dissipation operator equals R diag(\|speeds\|) R⁻¹ for every complete eigenbasis R. |
| `CFDLean.Roe.Spectral.roe_absolute_eigen` | M2-D | method-free | accepted | Every eigenvector of the Roe matrix with eigenvalue μ is an eigenvector of the dissipation operator with eigenvalue \|μ\|. |
| `CFDLean.Roe.Spectral.roe_matrix_reverse` | M2-O | method-free | accepted | Reversing the normal negates the Roe matrix. |
| `CFDLean.Roe.Spectral.roe_shift_reverse` | M2-O | method-free | accepted | Reversing the normal negates the shifted Roe matrix. |
| `CFDLean.Roe.Spectral.roe_projector_reverse` | M2-O | method-free | accepted | Reversing the normal exchanges the two acoustic projectors. |
| `CFDLean.Roe.Spectral.roe_speed_reverse` | M2-O | method-free | accepted | Reversing the normal negates the Roe wave speeds and reverses their order. |
| `CFDLean.Roe.Spectral.roe_absolute_reverse` | M2-O | method-free | accepted | The Roe dissipation operator is invariant under normal reversal. |
| `CFDLean.Roe.Spectral.roe_swap` | M2-O | method-free | accepted | The shifted Roe matrix, projectors and dissipation are symmetric in the two states. |
| `CFDLean.Boundary.wall_pressure_pos` | M4-W | method-free | accepted | An admissible state has positive pressure. |
| `CFDLean.JST1.Proofs.p1_1_0` | P1-1.0 | method-free | candidate | At admissible Euler states the entropy variables w are the derivative of the entropy U = −ρs/(γ−1). |
| `CFDLean.JST1.Proofs.p1_1_1` | P1-1.1 | method-free | candidate | Pointwise bounds of the 2×2 thermodynamic pencil of the ideal gas, with their equality cases. |
| `CFDLean.JST1.Proofs.p1_1_2` | P1-1.2 | method-free | candidate | For admissible states λ_γ[w]·[u] ≤ [w]·[ũ] ≤ Λ_γ[w]·[u], with ũ the enthalpy state (energy replaced by ρH). |
| `CFDLean.JST1.Proofs.p1_1_3` | P1-1.3 | method-free | candidate | [w]·[u] ≥ 0 for admissible Euler states (convexity of the entropy). |
| `CFDLean.JST1.Proofs.p1_1_4` | P1-1.4 | method-free | candidate | 3/4 < λ_γ < 1 < Λ_γ; λ_γ is strictly decreasing in γ > 1, tends to 1 as γ → 1⁺ and to 3/4 as γ → ∞, and 0.8258 < λ_1.4 < 0.8259. |
| `CFDLean.JST1.Proofs.p1_1_6` | P1-1.6 | method-free | candidate | λ_γ and Λ_γ are the best constants for two states: no larger lower and no smaller upper constant holds. |
| `CFDLean.JST1.Proofs.p1_2_0` | P1-2.0 | method-free | candidate | For the Euler equations the entropy flux potential ψ = w·F − Q equals ρv. |
| `CFDLean.JST1.Proofs.p1_4_0` | P1-4.0 | method-free | candidate | The momentum and energy entropy variables are v/(RT) and −1/(RT), and the viscous flux of their gradient is the Navier-Stokes flux. |
| `CFDLean.JST1.Proofs.p1_4_2` | P1-4.2 | method-free | candidate | The viscous matrix K(w̄) is positive semidefinite and linear (d ≤ 3, Stokes hypothesis, μ, κ ≥ 0, R > 0, w̄_E < 0). |
| `CFDLean.JST1.Proofs.p1_4_3b` | P1-4.3b | method-free | candidate | Admissible Euler states have negative energy entropy variable w_E < 0. |
| `CFDLean.JST1.Proofs.p1_4_4` | P1-4.4 | method-free | candidate | The viscous matrix is symmetric: G : K H = H : K G. |
| `CFDLean.JST1.Proofs.p2_8_0` | P2-8.0 | method-free | candidate | Every w with w_E < 0 is the entropy-variable image of exactly one admissible Euler state (entropy projection). |
| `CFDLean.JST1.Proofs.p2_9_3` | P2-9.3 | method-free | candidate | The Navier-Stokes K(w̄) with μ > 0 and the momentum projector satisfy the sharpness hypotheses for every nonzero normal. |
| `CFDLean.JST1.Proofs.p2_9_4` | P2-9.4 | method-free | candidate | No-slip and isothermal conditions are linear and constant in entropy variables: v = 0 ⟺ w_m = 0, T = T_w ⟺ w_E = −1/(R T_w). |
| `CFDLean.JST1.Proofs.p2_10_1` | P2-10.1 | method-free | candidate | The SST map T has kernel span{e_E + e_k, e_ω}, and the entropy η0 is constant along it. |
| `CFDLean.JST1.Proofs.p2_10_3` | P2-10.3 | method-free | candidate | The SST admissible set is convex, η0 is convex on it, and its gradient is monotone with equality iff T U_1 = T U_2. |
| `CFDLean.JST1.Proofs.p2_10_4` | P2-10.4 | method-free | candidate | Pointwise SST entropy production: the Π formula, Q ≥ 0, Π ≤ 0 if P_k ≤ μ_t Q, and the remainder bound. |
| `CFDLean.JST1.Proofs.p2_10_6` | P2-10.6 | method-free | candidate | The production limiter P_k = max(0, min(P*, c_l ε)) with ε, P* ≥ 0 satisfies (M4): P_k − ε ≤ P*. |
| `CFDLean.JST1.Proofs.p2_8_0b` | P2-8.0b | method-free | candidate | Convex combinations of entropy variables with w_E < 0 keep w_E < 0, so the projected boundary state exists. |
| `CFDLean.JST1.Proofs.p4_17_1` | P4-17.1 | method-free | candidate | Continuous SST entropy balance: ∂_t η0 + ∇·(v η0 + G) = Π for smooth solutions, with G = −v^η·F^v = θκ∇T (− θD_k∇k). |
| `CFDLean.JST1.Proofs.p4_18_1` | P4-18.1 | method-free | candidate | The Euler entropy −ρs/(γ−1) has a positive definite Hessian at admissible states. |
| `CFDLean.JST1.Proofs.p4_18_2` | P4-18.2 | method-free | candidate | The SST coupled entropy η0 has a positive semidefinite Hessian with null space span{e_E + e_k, e_ω}. |
| `CFDLean.JST1.Proofs.p5_20_1` | P5-20.1 | method-free | candidate | The paper's Euler state and M1's conservative state correspond one to one (toState, ofState inverse; density, momentum, energy agree). |
| `CFDLean.JST1.Proofs.p5_20_2` | P5-20.2 | method-free | candidate | The paper's pressure, admissibility, velocity and primitive-to-conservative map equal M1's. |
| `CFDLean.JST1.Proofs.p5_20_3` | P5-20.3 | method-free | candidate | The paper's Euler flux on a vector y equals M1's integrated physical flux on the area vector y, for every state. |
| `CFDLean.JST1.Proofs.p5_20_4` | P5-20.4 | method-free | candidate | The paper's entropy −ρs/(γ−1) and its entropy variables written in M1's primitive variables (ρ, v, p). |
| `CFDLean.Exec.FV.Contracts.Blocks.advection_modelContract` | BLK-INST | FVM | accepted | The one-dimensional advection model meets the exact-real model contract on a convex set. |
| `CFDLean.Exec.FV.Contracts.Blocks.advection2D_modelContract` | BLK-INST | FVM | accepted | The two-dimensional advection model meets the exact-real model contract on a convex set. |
| `CFDLean.Exec.FV.Contracts.Blocks.burgers_modelContract` | BLK-INST | FVM | accepted | The one-dimensional Burgers model meets the model contract on a closed interval. |
| `CFDLean.Exec.FV.Contracts.Blocks.burgers2D_modelContract` | BLK-INST | FVM | accepted | The diagonal Burgers model meets the model contract on a closed interval. |
| `CFDLean.Exec.FV.Contracts.Blocks.euler2D_modelContract` | BLK-INST | FVM | accepted | The two-dimensional Euler model meets the model contract on the strictly admissible set. |
| `CFDLean.Primitive.temperature_pos` | F7-THERMO | method-free | candidate | Positive density and pressure imply positive normalized temperature. |
| `CFDLean.Primitive.soundSpeed_pos` | F7-THERMO | method-free | candidate | The ideal-gas sound speed is positive on admissible primitive states. |
| `CFDLean.Exec.FV.Contracts.EulerFace.nativeThermodynamics_agree` | F7-THERMO | method-free | candidate | Primitive entropy density agrees with the native Euler entropy in both dimensions. |
| `CFDLean.Exec.FV.Contracts.EulerFace.normalProjection_pressure` | F7-THERMO | method-free | candidate | Normal reduction with a unit normal preserves pressure, including transverse kinetic energy. |
| `CFDLean.Exec.FV.Contracts.EulerFace.lineState_admissible` | F7-THERMO | method-free | candidate | The line conservative variables and MD64 line domain have the same positivity conditions. |
| `CFDLean.Exec.FV.Contracts.EulerFace.planarState_admissible` | F7-THERMO | method-free | candidate | The planar conservative variables and MD64 planar domain have the same positivity conditions. |

## Schemes (175)

| Theorem | ID | Methods | Status | Summary |
|---|---|---|---|---|
| `CFDLean.Roe.numericalFlux_consistency` | M2-F1 | method-free | accepted | The Roe numerical flux of two equal states is the physical flux. |
| `CFDLean.Roe.numericalFlux_reverse` | M2-F2 | method-free | accepted | Swapping the states and reversing the area vector negates the Roe numerical flux. |
| `CFDLean.Roe.numericalFlux_zero` | M2-F3 | method-free | accepted | The Roe numerical flux through a zero area vector is zero. |
| `CFDLean.Roe.numericalFlux_scale` | M2-F3 | method-free | accepted | The Roe numerical flux scales linearly with nonnegative multiples of the area vector. |
| `CFDLean.Roe.numericalFlux_upwind_left` | M2-F4 | method-free | accepted | If the Roe normal speed is at least the averaged sound speed, the Roe flux is the left physical flux (sonic case included). |
| `CFDLean.Roe.numericalFlux_upwind_right` | M2-F4 | method-free | accepted | If the Roe normal speed is at most minus the averaged sound speed, the Roe flux is the right physical flux (sonic case included). |
| `CFDLean.Roe.witness_intermediate_coordinates` | M2-C | method-free | accepted | The Roe intermediate state of the receding-state witness has the stated exact coordinates. |
| `CFDLean.Roe.positivity_counterexample` | M2-C | method-free | accepted | Two admissible states with positive averaged sound-speed square have a Roe intermediate state with negative density. |
| `CFDLean.Assembly.roe_global_balance` | M3-R | FVM | accepted | With Roe edge transfers the nodal residuals sum to the total boundary transfer. |
| `CFDLean.Assembly.outwardTransfer_eq` | M3-O | FVM | accepted | The outward Roe transfer of an edge at a node is the incidence times the edge Roe transfer. |
| `CFDLean.Assembly.roe_residual_reverse` | M3-O | FVM | accepted | Reversing a set of edges, with swapped endpoints and reversed area vectors, leaves every Roe residual unchanged. |
| `CFDLean.Assembly.roe_residual_reindex` | M3-O | FVM | accepted | The Roe residual commutes with relabeling of nodes, edges and boundary pieces with transported data. |
| `CFDLean.Assembly.roeTransfer_zero` | M3-O | FVM | accepted | An edge with zero area vector has zero Roe transfer. |
| `CFDLean.MedianDual.MeshData.roe_boundary_balance` | M3-G | FVM | accepted | On a concrete median-dual mesh the Roe residuals sum to the total boundary transfer. |
| `CFDLean.Assembly.constant_state_residual` | M3-C | FVM | accepted | For a common state with physical boundary transfers the residual is the physical flux through the metric defect. |
| `CFDLean.Assembly.constant_state_closed` | M3-C | FVM | accepted | A common state with physical boundary transfers has zero residual at every node with zero metric defect. |
| `CFDLean.MedianDual.MeshData.constant_state` | M3-C | FVM | accepted | On a conforming median-dual mesh a common state with physical boundary transfers has zero residual. |
| `CFDLean.Boundary.patchKind_coherent` | M4-B | FVM | accepted | The boundary kind is the same on all records of one primal face. |
| `CFDLean.Boundary.patchExterior_coherent` | M4-B | FVM | accepted | The prescribed exterior state is the same on all records of one primal face. |
| `CFDLean.Boundary.patchTransfer_wall` | M4-B | FVM | accepted | On a slip-wall record the patch transfer is the wall transfer at the owner state. |
| `CFDLean.Boundary.patchTransfer_symmetry` | M4-B | FVM | accepted | On an inviscid symmetry record the patch transfer is the wall transfer at the owner state. |
| `CFDLean.Boundary.patchTransfer_prescribed` | M4-B | FVM | accepted | On a prescribed-exterior record the patch transfer is the Roe transfer between owner and exterior states. |
| `CFDLean.Boundary.wall_mass` | M4-W | FVM | accepted | The wall transfer has zero mass component. |
| `CFDLean.Boundary.wall_energy` | M4-W | FVM | accepted | The wall transfer has zero energy component. |
| `CFDLean.Boundary.wall_momentum` | M4-W | FVM | accepted | The wall transfer's momentum is the owner pressure times the area vector. |
| `CFDLean.Boundary.wall_zero` | M4-W | FVM | accepted | The wall transfer through a zero area vector is zero. |
| `CFDLean.Boundary.wall_add` | M4-W | FVM | accepted | The wall transfer is additive in the area vector. |
| `CFDLean.Boundary.wall_smul` | M4-W | FVM | accepted | The wall transfer is homogeneous in the area vector. |
| `CFDLean.Boundary.wall_reverse` | M4-W | FVM | accepted | Reversing the area vector negates the wall transfer. |
| `CFDLean.Boundary.wall_eq_physical_iff` | M4-W | FVM | accepted | The wall transfer equals the physical flux iff the normal momentum is zero. |
| `CFDLean.Boundary.wall_eq_physical_iff_normalVelocity` | M4-W | FVM | accepted | For positive density and nonzero area the wall transfer equals the physical flux iff the normal velocity is zero. |
| `CFDLean.Boundary.prescribed_consistency` | M4-P | FVM | accepted | The prescribed-exterior Roe transfer with exterior state equal to the owner state is the physical flux. |
| `CFDLean.Boundary.prescribed_zero` | M4-P | FVM | accepted | The prescribed-exterior transfer through a zero area vector is zero. |
| `CFDLean.Boundary.prescribed_scale` | M4-P | FVM | accepted | The prescribed-exterior transfer scales with nonnegative multiples of the area vector. |
| `CFDLean.Boundary.prescribed_reverse` | M4-P | FVM | accepted | Swapping owner and exterior states and reversing the area negates the prescribed-exterior transfer. |
| `CFDLean.Boundary.prescribed_upwind_owner` | M4-P | FVM | accepted | If the Roe normal speed is at least the sound speed the prescribed-exterior transfer is the owner's physical flux. |
| `CFDLean.Boundary.prescribed_upwind_exterior` | M4-P | FVM | accepted | If the Roe normal speed is at most minus the sound speed the prescribed-exterior transfer is the exterior physical flux. |
| `CFDLean.Boundary.stationary_global_balance` | M4-R | FVM | accepted | With the selected boundary transfers the nodal residuals sum to the total boundary transfer. |
| `CFDLean.Boundary.stationary_mixed_balance` | M4-R | FVM | accepted | The total residual splits into prescribed-exterior Roe transfers and wall/symmetry transfers. |
| `CFDLean.Boundary.stationary_mass_balance` | M4-R | FVM | accepted | The total mass residual is the mass transfer through prescribed-exterior faces only. |
| `CFDLean.Boundary.stationary_energy_balance` | M4-R | FVM | accepted | The total energy residual is the energy transfer through prescribed-exterior faces only. |
| `CFDLean.Boundary.stationary_momentum_balance` | M4-R | FVM | accepted | The total momentum residual is the prescribed-exterior momentum transfer plus the wall/symmetry pressure forces. |
| `CFDLean.Boundary.meshResidual_eq` | M4-R | FVM | accepted | The concrete mesh residual is the M3 Roe residual with the selected patch transfers. |
| `CFDLean.Boundary.mesh_global_balance` | M4-R | FVM | accepted | On a concrete mesh the nodal residuals sum to the total patch transfer. |
| `CFDLean.Boundary.constructed_transfer_reindex` | M4-O | FVM | accepted | The constructed boundary transfers commute with relabeling, including boundary kinds and exterior data. |
| `CFDLean.Boundary.stationary_residual_reindex` | M4-O | FVM | accepted | The stationary residual commutes with relabeling of nodes, edges and boundary records. |
| `CFDLean.Boundary.mesh_residual_reindex` | M4-O | FVM | accepted | The concrete mesh residual commutes with relabeling of nodes, edges and boundary records. |
| `CFDLean.Boundary.transfer_compatible` | M4-C | FVM | accepted | With wall tangency or a matching exterior state the boundary transfer is the physical transfer. |
| `CFDLean.Boundary.stationary_common_defect` | M4-C | FVM | accepted | For a common state with compatible boundaries the residual is the physical flux through the metric defect. |
| `CFDLean.Boundary.stationary_common_closed` | M4-C | FVM | accepted | For a common state with compatible boundaries the residual vanishes at every node with zero metric defect. |
| `CFDLean.Boundary.stationary_common_correction` | M4-C | FVM | accepted | For a common state the residual is the defect flux plus the owned differences between constructed and physical transfers. |
| `CFDLean.Boundary.mesh_constant_state` | M4-C | FVM | accepted | On a conforming mesh a common admissible state with tangent walls and matching exterior data has zero residual. |
| `CFDLean.Boundary.mesh_common_correction` | M4-C | FVM | accepted | On a conforming mesh a common state's residual is the owned sum of patch transfer minus physical transfer. |
| `CFDLean.Time.mesh_residual_unused` | M5-V | FVM | accepted | The mesh residual vanishes at unused nodes. |
| `CFDLean.Time.Controls.hot_cold_residual` | M5-C | FVM | accepted | An incompatible hot/cold boundary control has the stated exact nonzero residual. |
| `CFDLean.Num.dissipativePairFlux_conservation` | MC-N.P1-2.6 | FVM | candidate | Central flux plus scalar second/fourth-difference dissipation with symmetric coefficients is antisymmetric and globally conservative. |
| `CFDLean.Num.dissipativePairFlux_freeStream` | MC-N.P1-2.7 | FVM | candidate | A uniform state with matching boundary data has zero residual for the dissipative pair-flux scheme. |
| `CFDLean.Num.WMesh.standardClosure_linear` | MC-N.P2-6.5b | FEM + FVM | candidate | For linear fluxes the standard boundary closure equals ½(B + diag β)F with weights (d+3):1. |
| `CFDLean.Num.quadratureClosure_freeStream` | MC-N.P2-8.2 | FVM | candidate | With a uniform state, physical boundary fluxes and matching quadrature normals the quadrature closure has zero residual. |
| `CFDLean.Num.quadratureClosure_linear` | MC-N.P2-8.3 | FVM | candidate | For linear fluxes the quadrature closure is ½(F_i β_i + Σ_k F_k Σ_q φ_qi φ_qk N_q). |
| `CFDLean.Burgers.Rusanov.consistent` | B0-F | FVM | accepted | The Burgers Rusanov (local Lax-Friedrichs) flux with wave speed max(\|uL\|, \|uR\|) equals the physical flux u²/2 on equal states. |
| `CFDLean.Scalar.FiniteVolume.rhs_constant` | B0-K | FVM | accepted | A consistent two-point flux gives a zero periodic finite-volume right-hand side on a constant state. |
| `CFDLean.Burgers.Schemes.RusanovForwardEuler.semidiscrete_constant` | B0-S | FVM | accepted | The Burgers Rusanov semidiscretization on ZMod N is zero on a constant state (composition of B0-F and B0-K). |
| `CFDLean.Burgers.Schemes.RusanovForwardEuler.semidiscrete_sum_zero` | B0-S | FVM | accepted | For dx ≠ 0 the Burgers Rusanov semidiscretization on ZMod N sums to zero (instance of B0-C). |
| `CFDLean.Burgers.Rusanov.monotone` | B1-M | FVM | accepted | The Burgers Rusanov flux is nondecreasing in the left state and nonincreasing in the right state. |
| `CFDLean.Burgers.Rusanov.abs_mean_le_waveSpeed` | B1-I | FVM | accepted | The mean of two states is bounded in absolute value by the Rusanov wave speed max(\|a\|, \|b\|). |
| `CFDLean.Burgers.Rusanov.step_eq_incrementalUpdate` | B1-I | FVM | accepted | The Burgers Rusanov Forward Euler step is in incremental form with C = (dt/dx)(a − ū)/2 and D = (dt/dx)(a + ū)/2. |
| `CFDLean.Burgers.Rusanov.waveSpeed_le_of_bounds` | B2-B | FVM | accepted | For states between m and M the Rusanov wave speed is at most max(\|m\|, \|M\|). |
| `CFDLean.Burgers.Rusanov.eval_lipschitz_left` | B3-K | FVM | accepted | For states with absolute value at most A the Burgers Rusanov flux is Lipschitz in the left state with constant 2A. |
| `CFDLean.Burgers.Rusanov.eval_lipschitz_right` | B3-K | FVM | accepted | For states with absolute value at most A the Burgers Rusanov flux is Lipschitz in the right state with constant 2A. |
| `CFDLean.Burgers.Rusanov.lipschitzOnBounds` | B3-K | FVM | accepted | Lipschitz certificate of the Burgers Rusanov flux on states between m and M with constants 2 max(\|m\|, \|M\|). |
| `CFDLean.JST1.Proofs.p1_2_5` | P1-2.5 | method-free | candidate | The Ismail-Roe flux is entropy conservative (Tadmor condition), symmetric, linear in the normal and consistent. |
| `CFDLean.JST1.Proofs.p1_2_6` | P1-2.6 | FVM | candidate | Central flux plus scalar second/fourth-difference dissipation with symmetric coefficients is antisymmetric and globally conservative. |
| `CFDLean.JST1.Proofs.p1_2_7` | P1-2.7 | FVM | candidate | A uniform state with matching boundary data has zero residual for the dissipative pair-flux scheme. |
| `CFDLean.JST1.Proofs.p1_3_1` | P1-3.1 | FVM | candidate | Under the first part of assumption (A) the mean over the cell splits of the nodal spectral sum Λ_i is Λ_i of the assembled coefficients. |
| `CFDLean.JST1.Proofs.p1_3_2` | P1-3.2 | FVM | candidate | The means over the cell splits of the linear nodal sums (Laplacian, sensor sums, counts) are exact, without (A). |
| `CFDLean.JST1.Proofs.p1_3_3` | P1-3.3 | FVM | candidate | Under (A) the mean over the splits of the JST pair dissipation is the dissipation with coefficient π^a Φ λ̂. |
| `CFDLean.JST1.Proofs.p1_3_4` | P1-3.4 | FVM | candidate | With share 1 (simplex mesh) the split-mean dissipation coefficient is the JST coefficient of eq. (jst). |
| `CFDLean.JST1.Proofs.p1_4_3` | P1-4.3 | FEM | candidate | The Galerkin viscous operator with one frozen K(w̄_T) per cell dissipates entropy: Σ w_i·R_i = −Σ ω\|T\| G:KG ≤ 0. |
| `CFDLean.JST1.Proofs.p2_6_5b` | P2-6.5b | FEM + FVM | candidate | For linear fluxes the standard boundary closure equals ½(B + diag β)F with weights (d+3):1. |
| `CFDLean.JST1.Proofs.p2_8_2` | P2-8.2 | FVM | candidate | With a uniform state, physical boundary fluxes and matching quadrature normals the quadrature closure has zero residual. |
| `CFDLean.JST1.Proofs.p2_8_3` | P2-8.3 | FVM | candidate | For linear fluxes the quadrature closure is ½(F_i β_i + Σ_k F_k Σ_q φ_qi φ_qk N_q). |
| `CFDLean.JST1.Proofs.p2_9_0` | P2-9.0 | FEM | candidate | Element balance: the viscous and wall terms of a cell produce −D^gal_T + Π^w_T plus the discrete wall flux. |
| `CFDLean.JST1.Proofs.p2_9_1` | P2-9.1 | FEM | candidate | Π^w_T ≤ D^gal_T/c for c > 0, so for c ≥ 1 the element term D^gal_T − Π^w_T is at least (1 − 1/c) D^gal_T ≥ 0. |
| `CFDLean.JST1.Proofs.p2_9_2` | P2-9.2 | FEM | candidate | c ≥ 1 is sharp for one wall element: for c < 1 there are nodal values with D^gal_T − Π^w_T < 0. |
| `CFDLean.JST1.Proofs.p2_10_5` | P2-10.5 | FVM | candidate | The matched k transport is conservative, reproduces uniform inflow k, and gives X_i ≤ 0 at wall nodes (M5). |
| `CFDLean.JST1.Proofs.p2_10_7` | P2-10.7 | FEM | candidate | The Galerkin dissipation with μ + μ_t splits into a laminar part and the turbulent part D_t, both nonnegative. |
| `CFDLean.JST1.Proofs.p2_10_8` | P2-10.8 | FEM + FVM | candidate | SST entropy bound: under (M1)-(M5) and (W_t) the semi-discrete entropy rate of the hat scheme obeys the bound of thm:sst. |
| `CFDLean.JST1.Proofs.p2_9_2b` | P2-9.2b | FEM | candidate | Sharpness with the Navier-Stokes K(w̄_T) and no-slip projector: for c < 1 some admissible nodal values give D^gal_T − Π^w_T < 0. |
| `CFDLean.JST1.Proofs.p2_10_8b` | P2-10.8b | FEM | candidate | On one simplex 0 ≤ D_t ≤ D^gal, and (W_t) holds without wall faces or for c ≥ 1 with D_t ≤ (1 − 1/c) D^gal. |
| `CFDLean.JST1.Proofs.p2_10_8c` | P2-10.8c | FEM + FVM | candidate | For differentiable SST trajectories the entropy rate d/dt Σ V_i η0(U_i) exists and obeys the bound of P2-10.8. |
| `CFDLean.JST1.Proofs.p3_14_1` | P3-14.1 | FEM + FVM | candidate | Entropy balance of the complete scheme: rate = B + Π² + Π⁴ − Σ ω_T(D^gal_T − Π^w_T) + wall flux, with Π² ≤ 0 and element terms ≥ 0 for c ≥ 1. |
| `CFDLean.JST1.Proofs.p3_14_3` | P3-14.3 | FEM + FVM | candidate | SST form of the complete scheme: the entropy rate exists and is bounded as in P3-14.1 with the SST terms of P2-10.8. |
| `CFDLean.JST1.Proofs.p4_15_1` | P4-15.1 | FVM | candidate | Wall-normal model of the fourth difference at a weak wall: L_k = (r−1)h f'(y_k) + ½(1+r²)h² f''(y_k) + O(h³) for a C³ profile, first order if r ≠ 1. |
| `CFDLean.JST1.Proofs.p4_15_2` | P4-15.2 | FVM | candidate | One-node balance of the fourth-difference wall term with the wall penalty: the unique wall slip −ϱL⁰/(1+ϱ) is opposite to the flow. |
| `CFDLean.JST1.Proofs.p4_15_3` | P4-15.3 | FVM | candidate | The momentum rows of the second-difference flux of the scheme are λε2(ρv_s − ρv_k), a difference without a power of h. |
| `CFDLean.JST1.Proofs.p4_15_4` | P4-15.4 | FEM + FVM | candidate | Cutting ε2 = ε4 = 0 on the wall-crossing edges removes only those dissipation terms, keeps the hypotheses of the complete scheme, and splits Π² and Π⁴ exactly. |
| `CFDLean.JST1.Proofs.p4_16_3` | P4-16.3 | FVM | candidate | ε2 ≤ 6κ2, ε4 ≤ 9κ4, and the weak effect of the scalar dissipation is at most d(6κ2 + 18n_Eκ4) Φmax σmax h \|Ω\| Gφ Gu. |
| `CFDLean.JST1.Proofs.p5_19_2` | P5-19.2 | method-free | candidate | The admissible Euler states form an open set, and the Ismail-Roe flux is Cⁿ for every n on admissible × admissible, diagonal included. |
| `CFDLean.JST1.Proofs.p5_19_3` | P5-19.3 | method-free | candidate | At every admissible state the Ismail-Roe flux differs from the mean of the Euler fluxes by at most C\|y\|\|u_k − u_i\|² near the diagonal, one constant for all vectors y. |
| `CFDLean.Burgers.fv1d_step_eq` | FV1D-B | FVM | accepted | The shared periodic Rusanov update agrees with the assembled B0 Forward Euler step in every cell. |
| `CFDLean.Euler1D.face_consistent` | FV1D-F | FVM | accepted | On equal admissible states the Euler numerical flux equals the M1 positive-unit-face flux. |
| `CFDLean.Euler1D.step_constant` | FV1D-K | FVM | accepted | One periodic Euler step preserves each admissible constant state. |
| `CFDLean.Euler1D.component_balance` | FV1D-C | FVM | accepted | One common step conserves the discrete integrals of density, x-momentum and total energy. |
| `CFDLean.Euler1D.step_admissible` | FVP-P | FVM | accepted | The local old-state CFL bound preserves strict M1 admissibility for one periodic Euler update. |
| `CFDLean.ScalarAdvection.flux_consistent` | SA-F | FVM | accepted | At equal states the upwind transfer equals the physical integrated face flux. |
| `CFDLean.ScalarAdvection.flux_reverse` | SA-F | FVM | accepted | Swapping the traces and reversing the area vector negates the transfer. |
| `CFDLean.ScalarAdvection.flux_zero_speed` | SA-F | FVM | accepted | A zero normal transport speed gives zero integrated transfer for every pair of states. |
| `CFDLean.ScalarAdvection.constant_residual` | SA-K | FVM | accepted | A closed cell with constant interior and exterior means has zero residual. |
| `CFDLean.ScalarAdvection.global_balance` | SA-C | FVM | accepted | The scalar residual sum equals the realized prescribed-boundary exchange. |
| `CFDLean.FixedEuler.flux_consistent` | E2-F | FVM | accepted | Equal Euler traces give the integrated physical flux. |
| `CFDLean.FixedEuler.flux_reverse` | E2-F | FVM | accepted | Reversing the area and exchanging Euler traces negates the Rusanov transfer. |
| `CFDLean.FixedEuler.constant_step` | E2-K | FVM | accepted | Area closure and a compatible realized boundary flux preserve a uniform state. |
| `CFDLean.FixedEuler.component_balance` | E2-C | FVM | accepted | Each conserved component changes by its realized boundary exchange. |
| `CFDLean.Burgers.Rusanov.eulerStep_monotoneOn` | E1P-2 | FVM | accepted | The periodic Burgers Forward Euler step preserves order on the shared CFL box. |
| `CFDLean.Burgers.Rusanov.eulerStep_l1_contraction` | E1P-2 | FVM | accepted | The conservative Burgers Forward Euler step contracts L¹ on the shared CFL box. |
| `CFDLean.Burgers.Rusanov.ssprk3Stages_mem_sharedBox` | E1S-2 | FVM | accepted | Every exact intermediate Euler and affine stage stays in the shared box. |
| `CFDLean.Burgers.Rusanov.ssprk3Step_mem_sharedBox` | E1S-2 | FVM | accepted | The exact SSPRK3 step retains the shared box under the E1P CFL. |
| `CFDLean.Burgers.Rusanov.ssprk3Step_monotoneOn` | E1S-2 | FVM | accepted | Positive Shu–Osher weights preserve the Euler ordering under the E1P CFL. |
| `CFDLean.Burgers.Rusanov.ssprk3Step_l1_contraction` | E1S-2 | FVM | accepted | The exact SSPRK3 step contracts the L¹ distance on the shared box. |
| `CFDLean.ScalarMUSCL.factorAt_range` | MD-MUSCL-F | FVM | accepted | The cellwise factor lies between zero and one. |
| `CFDLean.PeriodicScalarMUSCL.factor_eq_factorAt` | MD-MUSCL-F | FVM | accepted | The periodic factor is the generic factor on the four prescribed incidences. |
| `CFDLean.ScalarMUSCL.factorAt_bound` | MD-MUSCL-B | FVM | accepted | Each incident trace lies between the five stencil extrema. |
| `CFDLean.PeriodicScalarMUSCL.trace_bounds` | MD-MUSCL-B | FVM | accepted | Both periodic face slots satisfy their respective cell bounds. |
| `CFDLean.ScalarMUSCL.tracesWithFactor_zero` | MD-MUSCL-Z | FVM | accepted | Zero factors recover the ordered cell means. |
| `CFDLean.ScalarMUSCL.fluxWithFactor_zero` | MD-MUSCL-Z | FVM | accepted | Zero factors recover the first-order oriented transfers. |
| `CFDLean.ScalarMUSCL.residualWithFactor_zero` | MD-MUSCL-Z | FVM | accepted | Zero factors recover the first-order assembled residual. |
| `CFDLean.ScalarMUSCL.stepWithFactor_zero` | MD-MUSCL-Z | FVM | accepted | Zero factors recover the first-order scalar update. |
| `CFDLean.PeriodicScalarMUSCL.rawGradient_constant` | MD-MUSCL-K | FVM | accepted | Constant fields have zero recovered gradients. |
| `CFDLean.PeriodicScalarMUSCL.factor_constant` | MD-MUSCL-K | FVM | accepted | Constant fields have unit limiting factors. |
| `CFDLean.PeriodicScalarMUSCL.traces_constant` | MD-MUSCL-K | FVM | accepted | Constant fields have equal traces at every face. |
| `CFDLean.PeriodicScalarMUSCL.residual_constant` | MD-MUSCL-K | FVM | accepted | The periodic scalar MUSCL residual vanishes on constants. |
| `CFDLean.PeriodicScalarMUSCL.step_constant` | MD-MUSCL-K | FVM | accepted | One Forward Euler update preserves constants. |
| `CFDLean.PeriodicScalarMUSCL.residual_balance` | MD-MUSCL-C | FVM | accepted | The sum of periodic MUSCL residuals is zero. |
| `CFDLean.PeriodicScalarMUSCL.step_balance` | MD-MUSCL-C | FVM | accepted | The periodic MUSCL update preserves the volume-weighted integral. |
| `CFDLean.ScalarMUSCL.factorAt_reindex` | MD-MUSCL-R | FVM | accepted | The local limiter factor is invariant under bijective cell relabeling. |
| `CFDLean.ScalarMUSCL.limited_reindex` | MD-MUSCL-R | FVM | accepted | Recovered stencils, factors, traces, fluxes, residuals and steps commute with relabeling. |
| `CFDLean.ScalarMUSCL.factorAt_of_hull` | MD-MUSCL-A | FVM | accepted | The limiter is inactive when neighbor differences bound the offset hull. |
| `CFDLean.PeriodicScalarMUSCL.half_incidenceOffset` | MD-MUSCL-A | FVM | accepted | Each incident offset is half its signed lifted neighbor displacement. |
| `CFDLean.PeriodicScalarMUSCL.offsets_in_hull` | MD-MUSCL-A | FVM | accepted | Every periodic incidence offset belongs to its neighbor hull. |
| `CFDLean.PeriodicScalarMUSCL.chart_neighborDisplacement` | MD-MUSCL-A | FVM | accepted | Nonwrapping cardinal displacements equal canonical centroid differences. |
| `CFDLean.PeriodicScalarMUSCL.rawGradient_affine` | MD-MUSCL-A | FVM | accepted | Affine samples on a nonwrapping cardinal stencil recover the affine gradient. |
| `CFDLean.PeriodicScalarMUSCL.factor_affine` | MD-MUSCL-A | FVM | accepted | The periodic limiter stays inactive on nonwrapping cardinal affine samples. |
| `CFDLean.PeriodicScalarMUSCL.traces_affine` | MD-MUSCL-A | FVM | accepted | Both chart-local limited traces reproduce the affine midpoint value. |
| `CFDLean.Burgers.Rusanov.guarded_euler_monotone` | E1W-B-1 | FVM | accepted | Local center-slope bounds and face monotonicity imply order preservation on the product box. |
| `CFDLean.Burgers.Rusanov.product_l1_contraction` | E1W-B-1 | FVM | accepted | Any order preserving conservative map contracts L¹ on the product box. |
| `CFDLean.Exec.FV.Contracts.Blocks.rusanov_fluxContract` | BLK-INST | FVM | accepted | Rusanov satisfies the two oriented face identities using its admissible bar state. |
| `CFDLean.Exec.FV.Contracts.Blocks.advection_fluxContract` | BLK-INST | FVM | accepted | Signed upwind for one-dimensional advection satisfies the flux contract for any target set. |
| `CFDLean.Exec.FV.Contracts.Blocks.advection2D_fluxContract` | BLK-INST | FVM | accepted | Signed upwind for two-dimensional advection satisfies the flux contract with the normal velocity. |
| `CFDLean.Exec.FV.Contracts.Blocks.burgers_fluxContract` | BLK-INST | FVM | accepted | One-dimensional Burgers Rusanov satisfies the flux contract on any closed interval. |
| `CFDLean.Exec.FV.Contracts.Blocks.burgers2D_fluxContract` | BLK-INST | FVM | accepted | The existing diagonal Burgers transfer satisfies the flux contract on any closed interval. |
| `CFDLean.Exec.FV.Contracts.Blocks.euler2D_fluxContract` | BLK-INST | FVM | accepted | The indexed Euler transfer meets the split flux contract at half the maximum endpoint wave speed. |
| `CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_waveBounds` | BLK-EXT | FVM | accepted | Davis signal speeds bound the Burgers characteristic speed on the interval between the traces. |
| `CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_fluxContract` | BLK-EXT | FVM | accepted | Burgers HLL with an additive area projection meets the two-sided flux contract on any closed interval. |
| `CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_asymmetric` | BLK-EXT | FVM | accepted | For the asymmetric unit-area Burgers pair, HLL gives one half and Rusanov gives one quarter. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.fromSignals_equal` | BLK-HLLX-KERNEL | FVM | accepted | Coincident signal speeds give zero transfer in the polymorphic kernel. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.rate_abs` | BLK-HLLX-REFINE | FVM | accepted | The accepted real Davis rate is the absolute area projection times the larger absolute trace. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.consistent` | BLK-HLLX-REFINE | FVM | accepted | The real HLL transfer on equal traces agrees with the oriented physical Burgers flux. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.reversed` | BLK-HLLX-REFINE | FVM | accepted | Reversing the area and exchanging the two traces negates the real HLL transfer. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.zero_rate_of_coincident` | BLK-HLLX-REFINE | FVM | accepted | Coincident real Davis signals give zero HLL transfer and zero rate. |
| `CFDLean.Exec.FV.Contracts.Blocks.subcell_average_mem` | BLK-HO-LOCAL | FVM | accepted | A nonnegative unit-weight average of admissible subcell states lies in the same convex set. |
| `CFDLean.Exec.FV.Contracts.Blocks.subcell_central_cancel` | BLK-HO-LOCAL | FVM | accepted | The signed, equal-multiplier area groups cancel the central physical flux at each positive-weight sample. |
| `CFDLean.Exec.FV.Contracts.EulerFace.waveBound_sound` | F7-CONE | FVM | candidate | A verified upper pressure residual bounds the physical-root wave radius. |
| `CFDLean.Exec.FV.Contracts.EulerFace.selectedEulerFE_entropy` | F7-STAGES | FVM | candidate | The chosen real speeds give the conditional FE face balance and admissibility. |
| `CFDLean.Exec.FV.Contracts.EulerFace.replayReferenceCellFE_entropy` | F7-STAGES | FVM | candidate | A verified reference stage supplies the oriented face premises and its normalized CFL entry supplies the convex cap. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.pressureWall_components` | F8-WALL | FVM | candidate | A pressure wall has zero mass and energy transfers and pressure momentum in the area direction. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.reflectedWall_eq_rusanov` | F8-WALL | FVM | candidate | The reflected wall transfer equals Rusanov applied to the reflected state. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.wall_entropyPotential` | F8-WALL | FVM | candidate | The signed wall entropy contribution is given by the effective pressure ratio. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.reflectedWall_entropy_nonnegative` | F8-WALL | FVM | candidate | An admissible reflected wall has nonnegative outward entropy contribution at a dominating coefficient. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.classification_sound` | F8-OPEN | FVM | candidate | Open acoustic classification is equivalent to the exact squared-speed comparisons. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.classification_area_sound` | F8-OPEN | FVM | candidate | The squared-speed area test equals the subsonic, sonic and supersonic magnitude tests. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.subInflow_velocityProjections` | F8-OPEN | FVM | candidate | Subsonic inlet sampling fixes the intended normal and tangential projections. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.subOutflow_pressureOnly` | F8-OPEN | FVM | candidate | Subsonic outlet pressure changes only the momentum transfer. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.uniformPhysical_consistent` | F8-OPEN | FVM | candidate | All four open regimes return the physical transfer for matching uniform data. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.physicalLineTransfer_transverse` | F8-GEOMETRY | FVM | candidate | The physical boundary transfer preserves zero transverse momentum for line data. |

## Time (152)

| Theorem | ID | Methods | Status | Summary |
|---|---|---|---|---|
| `CFDLean.Time.euler_coordinates` | M5-U | method-free | accepted | The explicit Euler step subtracts (τ/v) times the residual in state coordinates. |
| `CFDLean.Time.euler_zero_step` | M5-U | method-free | accepted | A zero time step leaves the state unchanged. |
| `CFDLean.Time.euler_zero_residual` | M5-U | method-free | accepted | A zero residual leaves the state unchanged. |
| `CFDLean.Time.euler_amount` | M5-U | method-free | accepted | For nonzero volume the step changes the amount v·U by −τ times the residual. |
| `CFDLean.Time.mesh_point_amount` | M5-U | FVM | accepted | At a used node the mesh step changes the dual-volume amount by −τ times the old-state residual. |
| `CFDLean.Time.mesh_zero_step` | M5-U | FVM | accepted | Zero time steps leave every nodal state unchanged. |
| `CFDLean.Time.mesh_step_used` | M5-V | FVM | accepted | At a used node the mesh step is the explicit Euler update with its dual volume. |
| `CFDLean.Time.mesh_step_unused` | M5-V | FVM | accepted | At an unused node the mesh step holds the state. |
| `CFDLean.Time.mesh_amount_used` | M5-V | FVM | accepted | The total amount equals the amount summed over used nodes only. |
| `CFDLean.Time.Controls.unused_all` | M5-V | FVM | accepted | In the unused-node control the unused node has zero volume, zero residual and a held state. |
| `CFDLean.Time.mesh_amount_change` | M5-B | FVM | accepted | The step changes the total amount by minus the step-weighted sum of nodal residuals. |
| `CFDLean.Time.mesh_common_balance` | M5-B | FVM | accepted | With a common step on used nodes the total amount changes by −dt times the total patch transfer. |
| `CFDLean.Time.mesh_common_balance_physical` | M5-B | FVM | accepted | For admissible nodal and exterior states and a common nonnegative step the total amount changes by −dt times the total patch transfer. |
| `CFDLean.Time.mesh_component_balance` | M5-B | FVM | accepted | With a common step each amount component changes by −dt times its total boundary transfer. |
| `CFDLean.Time.mesh_mass_balance` | M5-B | FVM | accepted | With a common step the total mass changes only by the prescribed-exterior mass transfer. |
| `CFDLean.Time.mesh_energy_balance` | M5-B | FVM | accepted | With a common step the total energy changes only by the prescribed-exterior energy transfer. |
| `CFDLean.Time.mesh_momentum_balance` | M5-B | FVM | accepted | With a common step the total momentum changes by the prescribed-exterior transfer and the wall/symmetry pressure forces. |
| `CFDLean.Time.mesh_traction_mass` | M5-B | FVM | accepted | With only wall/symmetry boundaries a common step conserves total mass. |
| `CFDLean.Time.mesh_traction_energy` | M5-B | FVM | accepted | With only wall/symmetry boundaries a common step conserves total energy. |
| `CFDLean.Time.mesh_local_balance` | M5-L | FVM | accepted | With local steps the total amount changes by the edge step-difference defect plus owner-weighted boundary transfers. |
| `CFDLean.Time.mesh_local_balance_physical` | M5-L | FVM | accepted | For admissible data and nonnegative local steps the same edge-defect balance holds with the actual Roe transfers. |
| `CFDLean.Time.Controls.local_amount_change` | M5-L | FVM | accepted | In the standard control unequal local steps change the total amount by an exact nonzero vector. |
| `CFDLean.Time.Controls.local_nonconservation` | M5-L | FVM | accepted | In the standard control unequal local steps do not conserve the total amount. |
| `CFDLean.Time.Controls.local_updated_admissible` | M5-L | FVM | accepted | In the standard local-step control every updated state is admissible. |
| `CFDLean.Time.mesh_common_state` | M5-C | FVM | accepted | On a conforming mesh a compatible common admissible state is preserved by any nonnegative steps. |
| `CFDLean.Time.Controls.standard_mixed_common` | M5-C | FVM | accepted | On the standard tetrahedron with mixed boundary kinds a compatible moving state is preserved. |
| `CFDLean.Time.Controls.standard_wall_rest` | M5-C | FVM | accepted | On the all-wall standard tetrahedron a state at rest is preserved. |
| `CFDLean.Time.Controls.oblique_rest` | M5-C | FVM | accepted | On the oblique all-symmetry tetrahedron a state at rest is preserved. |
| `CFDLean.Time.Controls.two_cell_common` | M5-C | FVM | accepted | On the two-cell mesh with mixed boundaries a compatible moving state is preserved. |
| `CFDLean.Time.Controls.negative_density_update` | M5-C | FVM | accepted | A large step in the hot/cold control produces the stated update with negative density. |
| `CFDLean.Time.Controls.negative_update_not_admissible` | M5-C | FVM | accepted | The large-step hot/cold update is not admissible. |
| `CFDLean.Time.held_reindex` | M5-O | method-free | accepted | The held explicit step commutes with relabeling of nodes and transported data. |
| `CFDLean.Time.amount_reindex` | M5-O | method-free | accepted | The total amount is invariant under relabeling of nodes. |
| `CFDLean.Time.mesh_step_reindex` | M5-O | FVM | accepted | The mesh step commutes with relabeling of nodes, edges and boundary records with fully transported residual data. |
| `CFDLean.Time.Controls.transported_nonconstant` | M5-O | FVM | accepted | The relabeled two-cell step with nonconstant transported data equals the original step. |
| `CFDLean.Time.Controls.transported_fields_nonconstant` | M5-O | FVM | accepted | In the relabeling control the volumes, steps, states and exterior data differ between the swapped nodes and faces. |
| `CFDLean.Time.ForwardEuler.step_zero_rhs` | B0-T | method-free | accepted | A Forward Euler step with a zero right-hand side at the state returns the state. |
| `CFDLean.Time.ForwardEuler.step_constant` | B0-T | method-free | accepted | A Forward Euler step keeps a constant state when the right-hand side is zero on it. |
| `CFDLean.Time.ForwardEuler.step_sum` | B0-T | method-free | accepted | A Forward Euler step keeps the total sum when the right-hand side sums to zero. |
| `CFDLean.Burgers.Schemes.RusanovForwardEuler.step_preserves_constant` | B0-S | FVM | accepted | The Burgers Rusanov Forward Euler step on ZMod N keeps every constant state, for every dx and dt. |
| `CFDLean.Burgers.Schemes.RusanovForwardEuler.step_preserves_sum` | B0-S | FVM | accepted | For dx ≠ 0 the Burgers Rusanov Forward Euler step on ZMod N keeps the total sum of the cell averages. |
| `CFDLean.Burgers.Schemes.RusanovForwardEuler.step_preserves_integral` | B0-S | FVM | accepted | For dx ≠ 0 the Burgers Rusanov Forward Euler step on ZMod N keeps the discrete integral dx · Σ u. |
| `CFDLean.Burgers.Rusanov.step_totalVariation_le` | B1-S | FVM | accepted | For dx > 0, dt ≥ 0 and dt · a_i ≤ dx at every interface the Burgers Rusanov Forward Euler step does not increase the total variation, on any periodic grid. |
| `CFDLean.Burgers.Rusanov.step_bounds` | B1-S | FVM | accepted | For dx > 0, dt ≥ 0 and 2 · dt · a_i ≤ dx at every interface the Burgers Rusanov Forward Euler step keeps every lower and upper bound of the old state. |
| `CFDLean.Burgers.Schemes.RusanovForwardEuler.step_totalVariation_le` | B1-S | FVM | accepted | Total variation under the per-interface CFL hypothesis for the assembled scheme on ZMod N. |
| `CFDLean.Burgers.Schemes.RusanovForwardEuler.step_bounds` | B1-S | FVM | accepted | Bounds under the per-interface CFL 1/2 hypothesis for the assembled scheme on ZMod N. |
| `CFDLean.Time.SSP.ssprk2_forwardEuler` | B2-R | method-free | accepted | SSPRK2 over a Forward Euler map is Heun's method: u + (dt/2)(L(u) + L(u + dt L(u))). |
| `CFDLean.Time.SSP.ssprk2_mem` | B2-C | method-free | accepted | SSPRK2 keeps every convex set that the one-step map keeps. |
| `CFDLean.Time.SSP.ssprk3_mem` | B2-C | method-free | accepted | SSPRK3 keeps every convex set that the one-step map keeps. |
| `CFDLean.Time.SSP.ssprk2_le` | B2-C | method-free | accepted | SSPRK2 does not increase a functional that is convex on an invariant set and not increased by the one-step map. |
| `CFDLean.Time.SSP.ssprk3_le` | B2-C | method-free | accepted | SSPRK3 does not increase a functional that is convex on an invariant set and not increased by the one-step map. |
| `CFDLean.Time.SSP.iterate_mem` | B2-N | method-free | accepted | A one-step map that keeps a set keeps it for every number of steps. |
| `CFDLean.Time.SSP.iterate_le` | B2-N | method-free | accepted | A functional not increased by one step on an invariant set is not increased by n steps. |
| `CFDLean.Time.SSP.ssprk2_fixed` | B2-L | method-free | accepted | A fixed point of the one-step map is a fixed point of SSPRK2. |
| `CFDLean.Time.SSP.ssprk3_fixed` | B2-L | method-free | accepted | A fixed point of the one-step map is a fixed point of SSPRK3. |
| `CFDLean.Time.SSP.ssprk2_linear` | B2-L | method-free | accepted | A linear functional kept by the one-step map is kept by SSPRK2. |
| `CFDLean.Time.SSP.ssprk3_linear` | B2-L | method-free | accepted | A linear functional kept by the one-step map is kept by SSPRK3. |
| `CFDLean.Burgers.Rusanov.eulerStep_mem` | B2-B | FVM | accepted | For dx > 0, dt ≥ 0 and 2 · dt · max(\|m\|, \|M\|) ≤ dx the Burgers Rusanov Forward Euler map keeps the bounds m ≤ u ≤ M. |
| `CFDLean.Burgers.Rusanov.eulerStep_totalVariation_le` | B2-B | FVM | accepted | Under the same hypothesis the Forward Euler map does not increase the total variation of a state with m ≤ u ≤ M. |
| `CFDLean.Burgers.Rusanov.eulerStep_iterate_stable` | B2-S | FVM | accepted | After n Burgers Rusanov Forward Euler steps with one dt from the initial bounds, the bounds hold and the total variation is not larger. |
| `CFDLean.Burgers.Rusanov.ssprk2Step_iterate_stable` | B2-S | FVM | accepted | The same multi-step bounds and total-variation result for n SSPRK2 steps. |
| `CFDLean.Burgers.Rusanov.ssprk3Step_iterate_stable` | B2-S | FVM | accepted | The same multi-step bounds and total-variation result for n SSPRK3 steps. |
| `CFDLean.Burgers.Rusanov.ssprk2Step_sum` | B2-S | FVM | accepted | For dx ≠ 0 one Burgers Rusanov SSPRK2 step keeps the total sum of the cell values. |
| `CFDLean.Burgers.Rusanov.ssprk3Step_sum` | B2-S | FVM | accepted | For dx ≠ 0 one Burgers Rusanov SSPRK3 step keeps the total sum of the cell values. |
| `CFDLean.Burgers.Rusanov.ssprk2Step_constant` | B2-S | FVM | accepted | One Burgers Rusanov SSPRK2 step keeps every constant state. |
| `CFDLean.Burgers.Rusanov.ssprk3Step_constant` | B2-S | FVM | accepted | One Burgers Rusanov SSPRK3 step keeps every constant state. |
| `CFDLean.Scalar.FiniteVolume.muscl_step_totalVariation_le` | B3-T | FVM | accepted | Under dt · (3/2)(KL + KR) ≤ dx one MUSCL Forward Euler step does not increase the total variation of a state with m ≤ u ≤ M. |
| `CFDLean.Scalar.FiniteVolume.muscl_step_mem` | B3-T | FVM | accepted | Under dt · (3/2)(KL + KR) ≤ dx one MUSCL Forward Euler step keeps the bounds m ≤ u ≤ M. |
| `CFDLean.Burgers.Rusanov.musclEulerStep_mem` | B3-S | FVM | accepted | Under 6 · dt · max(\|m\|, \|M\|) ≤ dx the MUSCL-Rusanov Forward Euler step keeps the bounds, for every limiter in the minmod region. |
| `CFDLean.Burgers.Rusanov.musclEulerStep_totalVariation_le` | B3-S | FVM | accepted | Under 6 · dt · max(\|m\|, \|M\|) ≤ dx the MUSCL-Rusanov Forward Euler step does not increase the total variation. |
| `CFDLean.Burgers.Rusanov.musclEulerStep_iterate_stable` | B3-S | FVM | accepted | Bounds and total variation after n MUSCL-Rusanov Forward Euler steps with one dt from the initial bounds. |
| `CFDLean.Burgers.Rusanov.musclSsprk2Step_iterate_stable` | B3-S | FVM | accepted | Bounds and total variation after n MUSCL-Rusanov SSPRK2 steps. |
| `CFDLean.Burgers.Rusanov.musclSsprk3Step_iterate_stable` | B3-S | FVM | accepted | Bounds and total variation after n MUSCL-Rusanov SSPRK3 steps. |
| `CFDLean.Burgers.Rusanov.musclEulerStep_sum` | B3-S | FVM | accepted | For dx ≠ 0 one MUSCL-Rusanov Forward Euler step keeps the total sum of the cell values. |
| `CFDLean.Burgers.Rusanov.musclSsprk2Step_sum` | B3-S | FVM | accepted | For dx ≠ 0 one MUSCL-Rusanov SSPRK2 step keeps the total sum of the cell values. |
| `CFDLean.Burgers.Rusanov.musclSsprk3Step_sum` | B3-S | FVM | accepted | For dx ≠ 0 one MUSCL-Rusanov SSPRK3 step keeps the total sum of the cell values. |
| `CFDLean.Burgers.Rusanov.musclEulerStep_constant` | B3-S | FVM | accepted | One MUSCL-Rusanov Forward Euler step keeps every constant state. |
| `CFDLean.Burgers.Rusanov.musclSsprk2Step_constant` | B3-S | FVM | accepted | One MUSCL-Rusanov SSPRK2 step keeps every constant state. |
| `CFDLean.Burgers.Rusanov.musclSsprk3Step_constant` | B3-S | FVM | accepted | One MUSCL-Rusanov SSPRK3 step keeps every constant state. |
| `CFDLean.Scalar.FiniteVolume.muscl_step_totalVariation_le_bounded` | B3b-T | FVM | accepted | Under dt · (1 + θ/2)(KL + KR) ≤ dx one MUSCL Forward Euler step with a θ-bounded slope (θ ≤ 2) does not increase the total variation. |
| `CFDLean.Scalar.FiniteVolume.muscl_step_mem_bounded` | B3b-T | FVM | accepted | Under dt · (1 + θ/2)(KL + KR) ≤ dx one MUSCL Forward Euler step with a θ-bounded slope (θ ≤ 2) keeps the bounds m ≤ u ≤ M. |
| `CFDLean.Burgers.Rusanov.musclEulerStep_mem_bounded` | B3b-S | FVM | accepted | Under (4 + 2θ) · dt · max(\|m\|, \|M\|) ≤ dx the MUSCL-Rusanov Forward Euler step with a θ-bounded slope (θ ≤ 2) keeps the bounds. |
| `CFDLean.Burgers.Rusanov.musclEulerStep_totalVariation_le_bounded` | B3b-S | FVM | accepted | Under (4 + 2θ) · dt · max(\|m\|, \|M\|) ≤ dx the MUSCL-Rusanov Forward Euler step with a θ-bounded slope (θ ≤ 2) does not increase the total variation. |
| `CFDLean.Burgers.Rusanov.musclEulerStep_iterate_stable_bounded` | B3b-S | FVM | accepted | Bounds and total variation after n MUSCL-Rusanov Forward Euler steps with a θ-bounded slope (θ ≤ 2). |
| `CFDLean.Burgers.Rusanov.musclSsprk2Step_iterate_stable_bounded` | B3b-S | FVM | accepted | Bounds and total variation after n MUSCL-Rusanov SSPRK2 steps with a θ-bounded slope (θ ≤ 2). |
| `CFDLean.Burgers.Rusanov.musclSsprk3Step_iterate_stable_bounded` | B3b-S | FVM | accepted | Bounds and total variation after n MUSCL-Rusanov SSPRK3 steps with a θ-bounded slope (θ ≤ 2). |
| `CFDLean.Burgers.Rusanov.musclSsprk3Step_minmodFactor_iterate_stable` | B3b-S | FVM | accepted | MUSCL-Rusanov SSPRK3 with the minmod limiter: bounds and total variation after n steps under 6 · dt · max(\|m\|, \|M\|) ≤ dx. |
| `CFDLean.Burgers.Rusanov.musclSsprk3Step_mc_iterate_stable` | B3b-S | FVM | accepted | MUSCL-Rusanov SSPRK3 with the MC limiter: bounds and total variation after n steps under 8 · dt · max(\|m\|, \|M\|) ≤ dx. |
| `CFDLean.Burgers.Rusanov.musclSsprk3Step_superbee_iterate_stable` | B3b-S | FVM | accepted | MUSCL-Rusanov SSPRK3 with the superbee limiter: bounds and total variation after n steps under 8 · dt · max(\|m\|, \|M\|) ≤ dx. |
| `CFDLean.Burgers.Rusanov.musclSsprk3Step_vanLeer_iterate_stable` | B3b-S | FVM | accepted | MUSCL-Rusanov SSPRK3 with the van Leer limiter: bounds and total variation after n steps under 8 · dt · max(\|m\|, \|M\|) ≤ dx. |
| `CFDLean.Burgers.Rusanov.musclSsprk3Step_vanAlbada_iterate_stable` | B3b-S | FVM | accepted | MUSCL-Rusanov SSPRK3 with the van Albada limiter: bounds and total variation after n steps under 13/2 · dt · max(\|m\|, \|M\|) ≤ dx. |
| `CFDLean.Burgers.Rusanov.stepData_mem` | B3b-N | FVM | accepted | The four-cell state (0, 0, 1, 1) is between 0 and 1. |
| `CFDLean.Burgers.Rusanov.unlimited_step_leaves_bounds` | B3b-N | FVM | accepted | The unlimited MUSCL-Rusanov scheme is not bound preserving: from (0, 0, 1, 1) with dx = 1, dt = 1/10 one Forward Euler step gives 167/160 in cell 3. |
| `CFDLean.FV1D.Nonuniform.firstOrderStep_uniform` | FVN-U | FVM | accepted | On the uniform mesh with width dx and the FV1D Rusanov face, the non-uniform first-order step is the FV1D step in every cell. |
| `CFDLean.Burgers.Nonuniform.musclStep_uniform` | FVN-U | FVM | accepted | On the uniform mesh the Burgers MUSCL step with rescaled differences is the B3 MUSCL-Rusanov Forward Euler step, for every slope function. |
| `CFDLean.FV1D.Nonuniform.firstOrderStep_constant` | FVN-K | FVM | accepted | On a non-uniform mesh the first-order step keeps every constant state, for every two-point flux. |
| `CFDLean.FV1D.Nonuniform.musclStep_constant` | FVN-K | FVM | accepted | On a non-uniform mesh the MUSCL step keeps every constant state, for every two-point flux and every limiter with lim 0 0 = 0. |
| `CFDLean.FV1D.Nonuniform.update_weighted_sum` | FVN-C | FVM | accepted | The flux-form update on a non-uniform periodic mesh keeps the width-weighted sum of the states, for every face-flux function. |
| `CFDLean.Burgers.Nonuniform.firstOrderStep_mem` | FVN-B | FVM | accepted | Under the cell CFL dt (a(prev i) + a i) ≤ w i the first-order Burgers step on a non-uniform mesh keeps the bounds m ≤ u ≤ M. |
| `CFDLean.Burgers.Nonuniform.firstOrderStep_totalVariation_le` | FVN-B | FVM | accepted | Under the face CFL dt · a i ≤ min(w i, w(next i)) the first-order Burgers step on a non-uniform mesh does not increase the total variation. |
| `CFDLean.FV1D.Nonuniform.musclStep_mem` | FVN-M | FVM | accepted | For a monotone flux with the Lipschitz certificate, a θ-bounded slope and mesh ratio θ, the scalar MUSCL step keeps the bounds under the local cell CFL condition. |
| `CFDLean.FV1D.Nonuniform.musclStep_totalVariation_le` | FVN-M | FVM | accepted | For a monotone flux with the Lipschitz certificate, a θ-bounded slope and mesh ratio θ, the scalar MUSCL step does not increase the total variation under the local face CFL condition. |
| `CFDLean.Burgers.Nonuniform.musclStep_iterate_stable` | FVN-MB | FVM | accepted | Under 8 · dt · max(\|m\|, \|M\|) ≤ w i, a θ-bounded slope and mesh ratio θ, n Burgers MUSCL Forward Euler steps keep the bounds and do not increase the total variation. |
| `CFDLean.Burgers.Nonuniform.musclSsprk2Step_iterate_stable` | FVN-MB | FVM | accepted | The same non-uniform-mesh bounds and total-variation result for n Burgers MUSCL SSPRK2 steps. |
| `CFDLean.Burgers.Nonuniform.musclSsprk3Step_iterate_stable` | FVN-MB | FVM | accepted | The same non-uniform-mesh bounds and total-variation result for n Burgers MUSCL SSPRK3 steps. |
| `CFDLean.FixedMesh.step_balance` | MD-U | FVM | accepted | A common Forward Euler step changes total amount by the outward boundary exchange times minus the timestep. |
| `CFDLean.ScalarAdvection.constant_step` | SA-K | FVM | accepted | Compatible constant means remain constant at every common timestep on a closed cell. |
| `CFDLean.ScalarAdvection.step_balance` | SA-C | FVM | accepted | The weighted amount changes by minus the timestep times the outward boundary rate. |
| `CFDLean.ScalarAdvection.step_closed` | SA-C | FVM | accepted | A Forward Euler step on a mesh with empty boundary conserves scalar amount. |
| `CFDLean.FixedMesh.step_reindex` | FG-R | FVM | accepted | A cellwise Forward Euler update commutes with relabeling of fixed geometry and the field. |
| `CFDLean.Time.l1_contraction` | E1P-1 | method-free | accepted | Order and cell-sum preservation on a box imply finite L¹ contraction. |
| `CFDLean.Exec.FV.Contracts.Blocks.runTableau_preserves` | BLK-TIME | method-free | accepted | Every computed slot preserves the invariant under convex blends and the guard on each actual FE input. |
| `CFDLean.Exec.FV.Contracts.Blocks.fe_timeContract` | BLK-TIME | method-free | accepted | The existing Forward Euler tableau satisfies the time contract. |
| `CFDLean.Exec.FV.Contracts.Blocks.ssprk2_timeContract` | BLK-TIME | method-free | accepted | The existing SSPRK2 tableau has convex blend coefficients. |
| `CFDLean.Exec.FV.Contracts.Blocks.ssprk3_timeContract` | BLK-TIME | method-free | accepted | The existing SSPRK3 tableau has convex blend coefficients. |
| `CFDLean.Exec.FV.Contracts.Blocks.ssprk2_stageSafety` | BLK-TIME | method-free | accepted | The exact autonomous SSPRK2 FE guards follow from its two original stage premises. |
| `CFDLean.Exec.FV.Contracts.Blocks.ssprk3_stageSafety` | BLK-TIME | method-free | accepted | The exact autonomous SSPRK3 FE guards follow from its three original stage premises. |
| `CFDLean.Exec.FV.Contracts.Blocks.firstOrderRun_mem` | BLK-PATH | FVM | accepted | The shared FV step and a convex tableau compose to preserve every cell of the output under the actual-stage CFL. |
| `CFDLean.Exec.FV.Contracts.Blocks.indexedEuler_ssprk2_mem` | BLK-RECOVER | FVM | accepted | SSPRK2 on the exact-real indexed Euler kernel preserves strict admissibility under the actual-stage CFL. |
| `CFDLean.Exec.FV.Contracts.Blocks.indexedEuler_ssprk3_mem` | BLK-RECOVER | FVM | accepted | SSPRK3 on the exact-real indexed Euler kernel preserves strict admissibility under the actual-stage CFL. |
| `CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_run_mem` | BLK-EXT | FVM | accepted | The Burgers HLL flux contract gives interval preservation under the shared exact-real tableau theorem. |
| `CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_standardTableau_contract` | BLK-EXT | FVM | accepted | The HLL path can use Forward Euler, SSPRK2 and SSPRK3 through their existing time contracts. |
| `CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_periodicLine_mem` | BLK-EXT | FVM | accepted | Burgers HLL preserves its interval on a periodic line with positive cell widths and actual-stage CFL. |
| `CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_indexed_mem` | BLK-EXT | FVM | accepted | Diagonal Burgers HLL preserves its interval on a positive closed indexed mesh with admissible exterior traces and actual-stage CFL. |
| `CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_periodicGrid_mem` | BLK-EXT | FVM | accepted | Diagonal Burgers HLL preserves its interval on generated periodic grids with arbitrary shear and actual-stage CFL. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.periodicLine_mem` | BLK-HLLX-PATH | FVM | accepted | The shared real Burgers HLL periodic line run preserves the interval under the stage guards. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.indexed_mem` | BLK-HLLX-PATH | FVM | accepted | The shared real Burgers HLL indexed run preserves the interval under the stage guards and boundary contract. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.periodicGrid_mem` | BLK-HLLX-PATH | FVM | accepted | The shared real Burgers HLL generated-grid run preserves the interval under the stage guards. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.indexed_rusanov_mem` | BLK-HLLX-DRIVER | FVM | accepted | The stored indexed Rusanov FE step preserves the Burgers interval under the selected rate guard. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.driver_tableaux_contract` | BLK-HLLX-DRIVER | FVM | accepted | The autonomous FE and SSP tableaus use convex blends with their zero time offsets. |
| `CFDLean.Exec.FV.Contracts.Blocks.subcell_update_average` | BLK-HO-LOCAL | FVM | accepted | Averaging weighted subvolume updates advances the mean with the summed residual. |
| `CFDLean.Exec.FV.Contracts.Blocks.subcell_flux_mem` | BLK-HO-LOCAL | FVM | accepted | The flux witnesses yield an admissible subcell update under the occurrence-counted local CFL. |
| `CFDLean.Exec.FV.Contracts.Blocks.reconstructed_fe_mem` | BLK-HO-FE | FVM | accepted | The reconstructed finite-volume update preserves the convex domain under the sample-weighted CFL. |
| `CFDLean.Exec.FV.Contracts.Blocks.reconstructedRun_mem` | BLK-HO-PATH | FVM | accepted | The pure tableau preserves the domain when its actual FE inputs satisfy the reconstruction and CFL contracts. |
| `CFDLean.Exec.FV.Contracts.Entropy.Cartesian.checkedSSPRK3_sound` | MD64-B | FVM | accepted | The checked Cartesian SSPRK3 steps preserve mass and the accepted total quadratic entropy bound. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.eulerLineFieldSSP_localEntropy` | MD64-E-ENT | FVM | accepted | First-order Euler line SSPRK3 obeys the local integrated physical-entropy inequality under its stage conditions. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.eulerLineFieldSSP_globalEntropy` | MD64-E-ENT | FVM | accepted | First-order Euler line SSPRK3 bounds total physical entropy under its stage conditions. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.eulerLineFieldSSP_conserved` | MD64-E-ENT | FVM | accepted | Periodic Euler line SSPRK3 preserves every conserved component. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.exactEulerCartesianSSP_localEntropy` | MD64-E-ENT | FVM | accepted | First-order Cartesian Euler SSPRK3 obeys the local physical-entropy inequality under its stage conditions. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.exactEulerCartesianSSP_globalEntropy` | MD64-E-ENT | FVM | accepted | The Cartesian stage inequalities yield the volume-weighted total physical-entropy bound. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.exactEulerCartesianSSP_conserved` | MD64-E-ENT | FVM | accepted | Periodic Cartesian Euler SSPRK3 preserves the volume-weighted sum of every conserved component. |
| `CFDLean.Exec.FV.Contracts.EulerFace.selectedEulerSSP_entropy` | F7-STAGES | FVM | candidate | The FE balances compose with the existing SSPRK3 weights. |
| `CFDLean.Exec.FV.Contracts.EulerFace.replayReferenceCellSSP_entropy` | F7-STAGES | FVM | candidate | The three reference FE balances compose in the existing SSPRK3 tableau order. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.physicalFE_component_balance` | F8-COMPONENTS | FVM | candidate | The FE change of each conserved total equals the negative outward patch sum scaled by the timestep. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.physicalSSP_component_balance` | F8-COMPONENTS | FVM | candidate | SSPRK3 weights its three outward component transfers by one sixth, one sixth and two thirds. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.referenceSSP_entropy` | F8-ENTROPY | FVM | candidate | The checked three-stage and blend links instantiate the SSPRK3 entropy bound. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.referenceSSP_budgetUpper_sound` | F8-ENTROPY | FVM | candidate | The specific rational upper bound emitted for the checked SSPRK3 step dominates its signed entropy balance. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionBlend_ssprk2` | F9-BLEND-RECON-SSP | FVM | candidate | The SSPRK2 inequality weights the signed boundary terms and stage allowances by one half. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionBlend_ssprk3` | F9-BLEND-RECON-SSP | FVM | candidate | The SSPRK3 inequality weights the signed boundary terms and stage allowances by one sixth, one sixth and two thirds. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionBlend_rounded_ssprk2` | F9-BLEND-RECON-SSP | FVM | candidate | The SSPRK2 bound includes the signed arithmetic defect of its actual final combination. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionBlend_rounded_ssprk3` | F9-BLEND-RECON-SSP | FVM | candidate | The SSPRK3 bound weights its actual combination defects by two thirds and one. |
| `CFDLean.Exec.FV.Contracts.EulerHO.combinationEntropyWeighted_closed` | F9-BLEND-RECON-SSP | FVM | candidate | The volume-weighted cell defects sum to the signed difference of the corresponding total entropies. |

## Execution (522)

| Theorem | ID | Methods | Status | Summary |
|---|---|---|---|---|
| `CFDLean.Exec.axpby_size` | E0-K | FVM | accepted | The kernel linear combination returns an array of the smaller of the two sizes. |
| `CFDLean.Exec.run_size` | E0-K | FVM | accepted | Running a size-preserving step k times preserves the size. |
| `CFDLean.Exec.rusanov_eq` | E0-R | FVM | accepted | With real arithmetic the kernel flux is the Burgers Rusanov flux. |
| `CFDLean.Exec.represents_iff_eq_ofFn` | E0-R | FVM | accepted | An array represents a cell function on Fin n exactly when it is Array.ofFn of that function. |
| `CFDLean.Exec.axpby_refines` | E0-S | FVM | accepted | The kernel linear combination of two arrays represents the pointwise linear combination of the two cell functions. |
| `CFDLean.Exec.run_refines` | E0-N | FVM | accepted | k applications of a kernel step that refines T represent the k-fold iterate of T. |
| `CFDLean.Exec.sumArray_eq` | E0-D | FVM | accepted | The kernel sum diagnostic of an array that represents u is the sum of the cell values of u. |
| `CFDLean.Exec.totalVariationArray_eq` | E0-D | FVM | accepted | The kernel total-variation diagnostic of an array that represents u is the periodic total variation of u. |
| `CFDLean.Exec.instScalarReal_standard` | E0-K | FVM | accepted | The real instance of the kernel arithmetic is the standard real arithmetic of Mathlib, field by field. |
| `CFDLean.Exec.musclEulerStepArray_size` | E0b-K | FVM | accepted | The kernel MUSCL Euler step returns an array of the same size. |
| `CFDLean.Exec.musclSsprk2StepArray_size` | E0b-K | FVM | accepted | The kernel MUSCL SSPRK2 step returns an array of the same size. |
| `CFDLean.Exec.musclSsprk3StepArray_size` | E0b-K | FVM | accepted | The kernel MUSCL SSPRK3 step returns an array of the same size. |
| `CFDLean.Exec.min_eq` | E0b-L | FVM | accepted | With real arithmetic the kernel min, written −max(−a, −b), is the minimum. |
| `CFDLean.Exec.minmod_eq` | E0b-L | FVM | accepted | With real arithmetic the comparison-free kernel limiter max 0 (min a b) + min 0 (max a b) is the minmod limiter. |
| `CFDLean.Exec.musclEulerStepArray_refines` | E0b-S | FVM | accepted | If an array represents u, the kernel MUSCL Euler step of the array represents the MUSCL-minmod-Rusanov Forward Euler step of u on the periodic grid Fin n. |
| `CFDLean.Exec.musclSsprk2StepArray_refines` | E0b-S | FVM | accepted | The kernel MUSCL SSPRK2 step represents the MUSCL-Rusanov SSPRK2 step. |
| `CFDLean.Exec.musclSsprk3StepArray_refines` | E0b-S | FVM | accepted | The kernel MUSCL SSPRK3 step represents the MUSCL-Rusanov SSPRK3 step. |
| `CFDLean.Exec.run_musclEulerStepArray_bounds` | E0b-T | FVM | accepted | With real arithmetic, dx > 0, dt ≥ 0 and 6 · dt · max(\|m\|, \|M\|) ≤ dx, every entry stays in [m, M] after k kernel MUSCL Euler steps. |
| `CFDLean.Exec.run_musclSsprk3StepArray_bounds` | E0b-T | FVM | accepted | The same bounds result after k kernel MUSCL SSPRK3 steps. |
| `CFDLean.Exec.run_musclEulerStepArray_sum` | E0b-T | FVM | accepted | With real arithmetic and dx ≠ 0, k kernel MUSCL Euler steps keep the sum of the entries. |
| `CFDLean.Exec.run_musclSsprk3StepArray_sum` | E0b-T | FVM | accepted | With real arithmetic and dx ≠ 0, k kernel MUSCL SSPRK3 steps keep the sum of the entries. |
| `CFDLean.Exec.run_musclEulerStepArray_totalVariation_le` | E0b-T | FVM | accepted | Under the hypotheses of the bounds result, k kernel MUSCL Euler steps do not increase the total variation of the entries. |
| `CFDLean.Exec.run_musclSsprk3StepArray_totalVariation_le` | E0b-T | FVM | accepted | Under the hypotheses of the bounds result, k kernel MUSCL SSPRK3 steps do not increase the total variation of the entries. |
| `CFDLean.Exec.limiterEulerStepArray_size` | E0c-K | FVM | accepted | The kernel MUSCL Euler step with a limiter choice returns an array of the same size. |
| `CFDLean.Exec.limiterSsprk2StepArray_size` | E0c-K | FVM | accepted | The kernel MUSCL SSPRK2 step with a limiter choice returns an array of the same size. |
| `CFDLean.Exec.limiterSsprk3StepArray_size` | E0c-K | FVM | accepted | The kernel MUSCL SSPRK3 step with a limiter choice returns an array of the same size. |
| `CFDLean.Exec.isPos_eq` | E0c-L | FVM | accepted | With real arithmetic the kernel sign test is the decision of 0 < x. |
| `CFDLean.Exec.limiterSlope_eq` | E0c-L | FVM | accepted | With real arithmetic the kernel slope of each limiter (none, minmod, MC, superbee, van Leer, van Albada) is its mathematical slope function. |
| `CFDLean.Exec.Limiter.slopeBounded` | E0c-L | FVM | accepted | The slope function of every kernel limiter except none is θ-bounded with the constant of that limiter. |
| `CFDLean.Exec.Limiter.theta_le_two` | E0c-L | FVM | accepted | The bound constant of every kernel limiter is at most 2. |
| `CFDLean.Exec.limiterEulerStepArray_refines` | E0c-S | FVM | accepted | For every limiter, also none: the kernel MUSCL Euler step of an array that represents u represents the MUSCL-Rusanov Forward Euler step of u with that slope function. |
| `CFDLean.Exec.limiterSsprk2StepArray_refines` | E0c-S | FVM | accepted | For every limiter the kernel MUSCL SSPRK2 step represents the MUSCL-Rusanov SSPRK2 step. |
| `CFDLean.Exec.limiterSsprk3StepArray_refines` | E0c-S | FVM | accepted | For every limiter the kernel MUSCL SSPRK3 step represents the MUSCL-Rusanov SSPRK3 step. |
| `CFDLean.Exec.limiterEulerStepArray_minmod` | E0c-S | FVM | accepted | With the minmod choice the limiter kernel Euler step is the E0b MUSCL kernel step, for every arithmetic. |
| `CFDLean.Exec.limiterSsprk2StepArray_minmod` | E0c-S | FVM | accepted | With the minmod choice the limiter kernel SSPRK2 step is the E0b one, for every arithmetic. |
| `CFDLean.Exec.limiterSsprk3StepArray_minmod` | E0c-S | FVM | accepted | With the minmod choice the limiter kernel SSPRK3 step is the E0b one, for every arithmetic. |
| `CFDLean.Exec.run_limiterEulerStepArray_sum` | E0c-T | FVM | accepted | With real arithmetic and dx ≠ 0, k kernel MUSCL Euler steps keep the sum of the entries, for every limiter and for the unlimited scheme. |
| `CFDLean.Exec.run_limiterSsprk3StepArray_sum` | E0c-T | FVM | accepted | With real arithmetic and dx ≠ 0, k kernel MUSCL SSPRK3 steps keep the sum of the entries, for every limiter and for the unlimited scheme. |
| `CFDLean.Exec.run_limiterEulerStepArray_bounds` | E0c-T | FVM | accepted | For every limiter except none, with dx > 0, dt ≥ 0 and (4 + 2θ) · dt · max(\|m\|, \|M\|) ≤ dx, every entry stays in [m, M] after k kernel MUSCL Euler steps. |
| `CFDLean.Exec.run_limiterSsprk3StepArray_bounds` | E0c-T | FVM | accepted | The same bounds result after k kernel MUSCL SSPRK3 steps. |
| `CFDLean.Exec.run_limiterEulerStepArray_totalVariation_le` | E0c-T | FVM | accepted | Under the hypotheses of the bounds result, k kernel MUSCL Euler steps do not increase the total variation of the entries. |
| `CFDLean.Exec.run_limiterSsprk3StepArray_totalVariation_le` | E0c-T | FVM | accepted | Under the hypotheses of the bounds result, k kernel MUSCL SSPRK3 steps do not increase the total variation of the entries. |
| `CFDLean.Exec.FV1D.euler_refines` | FVA-E | FVM | accepted | All three coordinates of the real Euler array step represent the assembled FV1D update. |
| `CFDLean.Exec.burgers_nonuniform_refines` | FVNA-F | FVM | accepted | Over the reals the first-order non-uniform array kernel with the Burgers model stores the FVN first-order Burgers step on the mesh of the width array, in every cell. |
| `CFDLean.Exec.euler_nonuniform_refines` | FVNA-F | FVM | accepted | For γ > 1 and an array storing an admissible Euler field, the first-order non-uniform array kernel stores the FVN Euler step on the mesh of the width array, in all three components of every cell. |
| `CFDLean.Exec.nuLimiterEulerStepArray_refines` | FVNA-M | FVM | accepted | For every limiter, including none, the non-uniform MUSCL Forward Euler array kernel over the reals stores the FVN Burgers MUSCL step with the limiter's slope function. |
| `CFDLean.Exec.nuLimiterSsprk2StepArray_refines` | FVNA-M | FVM | accepted | For every limiter the non-uniform MUSCL SSPRK2 array kernel over the reals stores the FVN Burgers MUSCL SSPRK2 step. |
| `CFDLean.Exec.nuLimiterSsprk3StepArray_refines` | FVNA-M | FVM | accepted | For every limiter the non-uniform MUSCL SSPRK3 array kernel over the reals stores the FVN Burgers MUSCL SSPRK3 step. |
| `CFDLean.Exec.burgers_nonuniformStepArray_uniform` | FVNA-U | FVM | accepted | If every width equals dx > 0, the first-order non-uniform kernel with the real Burgers model is the FVA stepArray with dx. |
| `CFDLean.Exec.euler_nonuniformStepArray_uniform` | FVNA-U | FVM | accepted | If every width equals dx > 0, the first-order non-uniform kernel with the real Euler model is the FVA stepArray with dx, for every γ. |
| `CFDLean.Exec.nuLimiterEulerStepArray_uniform` | FVNA-U | FVM | accepted | If every width equals dx > 0, the non-uniform MUSCL Forward Euler kernel is the E0c limiterEulerStepArray with dx, for every limiter. |
| `CFDLean.Exec.nuLimiterSsprk2StepArray_uniform` | FVNA-U | FVM | accepted | If every width equals dx > 0, the non-uniform MUSCL SSPRK2 kernel is the E0c limiterSsprk2StepArray with dx, for every limiter. |
| `CFDLean.Exec.nuLimiterSsprk3StepArray_uniform` | FVNA-U | FVM | accepted | If every width equals dx > 0, the non-uniform MUSCL SSPRK3 kernel is the E0c limiterSsprk3StepArray with dx, for every limiter. |
| `CFDLean.Exec.burgers_nonuniformStepArray_weighted_sum` | FVNA-T | FVM | accepted | The first-order Burgers non-uniform array kernel keeps the width-weighted sum ∑ w[i] u[i] for positive widths of the array size. |
| `CFDLean.Exec.nuLimiterEulerStepArray_weighted_sum` | FVNA-T | FVM | accepted | For every limiter the non-uniform MUSCL Forward Euler array kernel keeps the width-weighted sum ∑ w[i] u[i]. |
| `CFDLean.Exec.nuLimiterSsprk2StepArray_weighted_sum` | FVNA-T | FVM | accepted | For every limiter the non-uniform MUSCL SSPRK2 array kernel keeps the width-weighted sum ∑ w[i] u[i]. |
| `CFDLean.Exec.nuLimiterSsprk3StepArray_weighted_sum` | FVNA-T | FVM | accepted | For every limiter the non-uniform MUSCL SSPRK3 array kernel keeps the width-weighted sum ∑ w[i] u[i]. |
| `CFDLean.Exec.euler_nonuniformStepArray_weighted_sum` | FVNA-T | FVM | accepted | For every γ the first-order Euler non-uniform array kernel keeps the width-weighted sums of density, x-momentum and total energy, each separately. |
| `CFDLean.Exec.burgers_nonuniformStepArray_bounds` | FVNA-T | FVM | accepted | If every entry lies in [m, M] and the FVN-B cell condition dt (a(i-1) + a i) ≤ w[i] holds, the first-order Burgers non-uniform array kernel keeps every entry in [m, M]. |
| `CFDLean.Exec.burgers_nonuniformStepArray_totalVariation_le` | FVNA-T | FVM | accepted | Under the FVN-B face condition dt · a i ≤ min(w[i], w[i+1]) the first-order Burgers non-uniform array kernel does not increase the total variation of the entries. |
| `CFDLean.Exec.run_nuLimiterEulerStepArray_stable` | FVNA-T | FVM | accepted | For a limiter other than none with mesh ratio L.theta, 0 ≤ dt, entries in [m, M] and 8 · dt · max(\|m\|, \|M\|) ≤ w[i], any number of non-uniform MUSCL Forward Euler kernel steps keep [m, M] and do not increase the total variation. |
| `CFDLean.Exec.run_nuLimiterSsprk2StepArray_stable` | FVNA-T | FVM | accepted | The same bounds and total-variation result for any number of non-uniform MUSCL SSPRK2 kernel steps. |
| `CFDLean.Exec.run_nuLimiterSsprk3StepArray_stable` | FVNA-T | FVM | accepted | The same bounds and total-variation result for any number of non-uniform MUSCL SSPRK3 kernel steps. |
| `CFDLean.Exec.E1.value_isSome` | E1-1 | method-free | accepted | Decoder succeeds exactly on finite binary64 values. |
| `CFDLean.Exec.EulerTraces.face_admissible` | FVT-A | FVM | accepted | Every oriented face receives two admissible selected traces when all means are admissible. |
| `CFDLean.Exec.EulerTraces.pair_sum` | FVT-M | FVM | accepted | The selected pair sums componentwise to twice its parent mean. |
| `CFDLean.Exec.EulerTraces.retain_raw` | FVT-R | FVM | accepted | An admissible raw pair is retained exactly. |
| `CFDLean.Exec.EulerTraces.face_constant` | FVT-K | FVM | accepted | Every face reconstructs the constant pair for a limiter that vanishes at zero. |
| `CFDLean.Exec.EulerTraces.face_admissible_m1` | FVT-A | FVM | accepted | Both selected real traces satisfy M1 admissibility whenever every parent mean satisfies M1 admissibility. |
| `CFDLean.Exec.burgersWenoStep_refines` | B-F | FVM | accepted | A Burgers WENO forward stage agrees with the exact-real graded finite-volume step. |
| `CFDLean.Exec.burgersWenoSsprk3_refines` | B-3 | FVM | accepted | The three native stages over the reals agree with SSPRK3 on the same periodic mesh. |
| `CFDLean.Exec.FV1D.eulerCell_refines` | E-T | FVM | accepted | Native reconstructed pairs over the reals agree with the mathematical Euler cell traces. |
| `CFDLean.Exec.FV1D.eulerReconstructedStep_refines` | E-F | FVM | accepted | The reconstructed native step over the reals agrees with the oriented M1 Euler flux update. |
| `CFDLean.Exec.FV1D.selectEulerPair_valid` | E-A | FVM | accepted | Both selected endpoints pass the validity test when their mean passes. |
| `CFDLean.Exec.FV1D.positiveState_iff_m1` | E-A | FVM | accepted | The exact-real endpoint test agrees with M1 conservative-state admissibility. |
| `CFDLean.Exec.Mesh2D.interior_refines` | FGA-F | FVM | accepted | Each stored interior upwind flux reads the mathematical owner and neighbor. |
| `CFDLean.Exec.Mesh2D.boundary_refines` | FGA-F | FVM | accepted | Each stored boundary upwind flux uses the corresponding exterior mean. |
| `CFDLean.Exec.Mesh2D.scatter_refines` | FGA-R | FVM | accepted | Reading a sequential scatter equals the signed mathematical residual at that cell. |
| `CFDLean.Exec.Mesh2D.scalar_step_refines` | FGA-U | FVM | accepted | One indexed scalar step represents the fixed-geometry upwind update at every cell. |
| `CFDLean.Exec.Mesh2D.Euler.flux_refines` | E2-U | FVM | accepted | The executable area-vector Rusanov face agrees with its physical Euler specification. |
| `CFDLean.Exec.Mesh2D.Euler.euler_step_refines` | E2-U | FVM | accepted | The shared array step realizes one mathematical Euler step at each cell. |
| `CFDLean.Exec.E1.propagation_bound` | E1P-3 | FVM | accepted | Local per-cell bounds accumulate linearly in weighted L¹ along a box-checked trace. |
| `CFDLean.Exec.E1.cell_error_le` | E1P-3, E1S-3 | FVM | accepted | The weighted L¹ arithmetic bound divided by positive cell width bounds each cell. |
| `CFDLean.Exec.E1.checkPropagation_sound` | E1P-4 | FVM | accepted | The returned rational prefix bounds enclose the decoded trace relative to the exact-real discrete trajectory. |
| `CFDLean.Exec.E1.E1M.cast_isPos` | E1M-1 | FVM | accepted | The rational strict sign test agrees with the real test on the cast argument. |
| `CFDLean.Exec.E1.SSPRK3.step_words` | E1S-1 | FVM | accepted | Accepted stage words equal the five observations of the logical SSPRK3 step. |
| `CFDLean.Exec.E1.SSPRK3.local_bound` | E1S-1 | FVM | accepted | Three Euler and two affine budgets plus coefficient error enclose the weighted local discrepancy. |
| `CFDLean.Exec.E1.SSPRK3.propagation_bound` | E1S-3 | FVM | accepted | Local arithmetic budgets bound every prefix of a variable-timestep SSPRK3 trajectory. |
| `CFDLean.Exec.E1.SSPRK3.checkTrace_sound` | E1S-4 | FVM | accepted | An accepted trace matches the logical stages and satisfies every returned weighted L¹ and per-cell bound. |
| `CFDLean.Exec.Mesh2D.Periodic.geometry_refines` | MD-MESH-X | FVM | accepted | Over the reals, the generated indexed mesh fields agree after relabeling. |
| `CFDLean.Exec.Mesh2D.Periodic.points_refine` | MD-MESH-X | FVM | accepted | Over the reals, generated centroids, midpoints and squared scale agree. |
| `CFDLean.Exec.Mesh2D.Periodic.seam_refines` | MD-MESH-LR | FVM | accepted | Indexed labels, displacements and offsets refine the mathematical stencil over the reals. |
| `CFDLean.Exec.Mesh2D.PeriodicMUSCL.incidences_refine` | MD-MUSCL-X-I | FVM | accepted | Indexed opposite labels and offsets agree with the four exact incidences. |
| `CFDLean.Exec.Mesh2D.PeriodicMUSCL.rawGradients_refine` | MD-MUSCL-X-I | FVM | accepted | The indexed stencil solve agrees with the exact LR-A1 gradient. |
| `CFDLean.Exec.Mesh2D.PeriodicMUSCL.factors_refine` | MD-MUSCL-X-I | FVM | accepted | Stage-local indexed limiter factors agree with the exact limiter. |
| `CFDLean.Exec.Mesh2D.PeriodicMUSCL.refStep_first` | MD-MUSCL-X-E | FVM | accepted | The first-order reference is the accepted scalar geometry step. |
| `CFDLean.Exec.Mesh2D.PeriodicMUSCL.refStep_musclNone` | MD-MUSCL-X-E | FVM | accepted | The unlimited reference uses the accepted factor-one step. |
| `CFDLean.Exec.Mesh2D.PeriodicMUSCL.refStep_musclBJ` | MD-MUSCL-X-E | FVM | accepted | The limited reference is the accepted periodic scalar MUSCL step. |
| `CFDLean.Exec.Mesh2D.PeriodicMUSCL.traces_refine` | MD-MUSCL-X-E | FVM | accepted | The ordered indexed trace pair equals the mode's real reference. |
| `CFDLean.Exec.Mesh2D.PeriodicMUSCL.transfers_refine` | MD-MUSCL-X-E | FVM | accepted | One upwind transfer per indexed face equals the mathematical flux. |
| `CFDLean.Exec.Mesh2D.PeriodicMUSCL.residual_refine` | MD-MUSCL-X-E | FVM | accepted | Indexed scatter agrees with the exact conservative residual. |
| `CFDLean.Exec.FV1D.eulerMusclCell_refines` | U-L1 | FVM | accepted | Selected Euler MUSCL traces agree with the exact-real pair. |
| `CFDLean.Exec.FV1D.eulerMusclStep_refines` | U-L2 | FVM | accepted | The Euler MUSCL step represents the oriented mathematical update. |
| `CFDLean.Exec.FV1D.eulerMusclCell_minmod` | U-L3 | FVM | accepted | Aligned widths give the accepted minmod endpoints. |
| `CFDLean.Exec.FV1D.eulerMusclStep_minmod` | U-L3 | FVM | accepted | Aligned widths give the accepted minmod Forward Euler array. |
| `CFDLean.Exec.FV1D.eulerMusclCell_admissible` | U-L4 | FVM | accepted | Both selected MUSCL endpoints are admissible for an admissible owner. |
| `CFDLean.Exec.FV1D.eulerMusclCell_constant` | U-L5 | FVM | accepted | Both selected MUSCL endpoints preserve an admissible constant. |
| `CFDLean.Exec.FV1D.eulerMusclStep_constant` | U-L5 | FVM | accepted | The Euler MUSCL Forward Euler array preserves an admissible constant. |
| `CFDLean.Exec.FV1D.eulerMusclStep_weightedTotals` | U-L6 | FVM | accepted | The Euler MUSCL step preserves each of the three exact weighted totals. |
| `CFDLean.Exec.burgersNonuniformSsprk2_refines` | U-B1 | FVM | accepted | Graded first-order Burgers SSPRK2 represents its exact-real composition. |
| `CFDLean.Exec.burgersNonuniformSsprk3_refines` | U-B1 | FVM | accepted | Graded first-order Burgers SSPRK3 represents its exact-real composition. |
| `CFDLean.Exec.burgersWenoSsprk2_refines` | U-B1 | FVM | accepted | Graded WENO Burgers SSPRK2 represents its exact-real composition. |
| `CFDLean.Exec.burgersNonuniformSsprk2Stages_weightedTotal` | U-B2 | FVM | accepted | Every graded first-order Burgers SSPRK2 stage preserves the weighted total. |
| `CFDLean.Exec.burgersNonuniformSsprk3Stages_weightedTotal` | U-B2 | FVM | accepted | Every graded first-order Burgers SSPRK3 stage preserves the weighted total. |
| `CFDLean.Exec.burgersWenoSsprk2Stages_weightedTotal` | U-B2 | FVM | accepted | Every graded WENO Burgers SSPRK2 stage preserves the weighted total. |
| `CFDLean.Exec.burgersNonuniformSsprk2Stages_constant` | U-B3 | FVM | accepted | Every graded first-order Burgers SSPRK2 stage preserves constants. |
| `CFDLean.Exec.burgersNonuniformSsprk3Stages_constant` | U-B3 | FVM | accepted | Every graded first-order Burgers SSPRK3 stage preserves constants. |
| `CFDLean.Exec.burgersWenoSsprk2Stages_constant` | U-B3 | FVM | accepted | Every graded WENO Burgers SSPRK2 stage preserves constants. |
| `CFDLean.Exec.FV1D.eulerSsprk2Step_refines` | U-S1 | FVM | accepted | Euler SSPRK2 stores the selected exact-real FE composition. |
| `CFDLean.Exec.FV1D.eulerSsprk3Step_refines` | U-S1 | FVM | accepted | Euler SSPRK3 stores the selected exact-real FE composition. |
| `CFDLean.Exec.FV1D.eulerSsprk2Stages_weightedTotals` | U-S2 | FVM | accepted | Every Euler SSPRK2 FE output and blend preserves the exact weighted totals. |
| `CFDLean.Exec.FV1D.eulerSsprk3Stages_weightedTotals` | U-S2 | FVM | accepted | Every Euler SSPRK3 FE output and blend preserves the exact weighted totals. |
| `CFDLean.Exec.FV1D.eulerSsprk2Stages_constant` | U-S3 | FVM | accepted | Every Euler SSPRK2 FE output and blend preserves an admissible constant. |
| `CFDLean.Exec.FV1D.eulerSsprk3Stages_constant` | U-S3 | FVM | accepted | Every Euler SSPRK3 FE output and blend preserves an admissible constant. |
| `CFDLean.Exec.FV1D.eulerSsprk2Stage_tracesAdmissible` | U-S4 | FVM | accepted | The selected faces are admissible at an admissible Euler SSPRK2 FE input. |
| `CFDLean.Exec.FV1D.eulerSsprk3Stage_tracesAdmissible` | U-S4 | FVM | accepted | The selected faces are admissible at an admissible Euler SSPRK3 FE input. |
| `CFDLean.Exec.FV1D.eulerStep_dispatch` | U-I | FVM | accepted | The shared selectors dispatch Euler to the frozen array kernels. |
| `CFDLean.Exec.E1.Interval.round_encloses` | E1I-B-1 | method-free | accepted | Outward rounding preserves enclosure. |
| `CFDLean.Exec.E1.Interval.singleton_encloses` | E1I-B-1 | method-free | accepted | The finite represented dyadic input lies in its singleton. |
| `CFDLean.Exec.E1.Interval.singleton_endpoints` | E1I-B-1 | method-free | accepted | A successful singleton has both endpoints equal to the represented value. |
| `CFDLean.Exec.E1.Interval.add_encloses` | E1I-B-1 | method-free | accepted | Endpoint addition encloses the real sum. |
| `CFDLean.Exec.E1.Interval.sub_encloses` | E1I-B-1 | method-free | accepted | Opposite-endpoint subtraction encloses the real difference. |
| `CFDLean.Exec.E1.Interval.neg_encloses` | E1I-B-1 | method-free | accepted | Reversed negated endpoints enclose the real negation. |
| `CFDLean.Exec.E1.Interval.mul_encloses` | E1I-B-1 | method-free | accepted | The four endpoint products enclose the real product. |
| `CFDLean.Exec.E1.Interval.div_encloses` | E1I-B-1 | method-free | accepted | The four endpoint quotients enclose the real quotient on successful guarded division. |
| `CFDLean.Exec.E1.Interval.divisor_ne_zero` | E1I-B-1 | method-free | accepted | The division guard excludes zero from the entire real divisor interval. |
| `CFDLean.Exec.E1.Interval.absolute_encloses` | E1I-B-1 | method-free | accepted | The absolute value hull encloses every represented absolute value. |
| `CFDLean.Exec.E1.Interval.maximum_encloses` | E1I-B-1 | method-free | accepted | The total maximum hull encloses the real maximum. |
| `CFDLean.Exec.E1.Interval.compareLE_sound` | E1I-B-1 | method-free | accepted | Determined non-strict comparisons agree with every represented real pair. |
| `CFDLean.Exec.E1.Interval.compareLT_sound` | E1I-B-1 | method-free | accepted | Determined strict comparisons agree with every represented real pair. |
| `CFDLean.Exec.E1.Interval.positive_sound` | E1I-B-1 | method-free | accepted | The determined strict sign agrees with every represented real argument. |
| `CFDLean.Exec.E1.Interval.scalar_min_encloses` | E1I-B-1 | method-free | accepted | The composed minimum encloses the real scalar minimum. |
| `CFDLean.Exec.E1.Interval.maxmodSame_encloses` | E1I-B-1 | method-free | accepted | The existing comparison-free maxmodSame expression preserves inclusion. |
| `CFDLean.Exec.E1.Interval.check_sound` | E1I-B-3 | method-free | accepted | The generic checker binds the observed words and encloses the exact trajectory at every prefix. |
| `CFDLean.Exec.E1.Interval.auditSign_agrees` | E1I-M-1 | FVM | accepted | A successful product sign audit agrees with the exact real sign. |
| `CFDLean.Exec.E1.Interval.audit_guard_agrees` | E1I-M-1 | FVM | accepted | Each owner-cell guard agrees on all real differences in its interval inputs. |
| `CFDLean.Exec.E1.Interval.limiterSlope_fits` | E1I-M-1 | FVM | accepted | All six slope limiters enclose their exact real result after guard validation. |
| `CFDLean.Exec.E1.Interval.auditedStep_eq` | E1I-M-1 | FVM | accepted | The audited stage composition agrees with the selected scalar-polymorphic kernel. |
| `CFDLean.Exec.E1.Interval.auditedStep_fits` | E1I-M-1 | FVM | accepted | The audited FE and SSP interval stages enclose the corresponding exact real update. |
| `CFDLean.Exec.E1.Interval.musclAdapter_sound` | E1I-M-2 | FVM | accepted | The MUSCL adapter advances enclosures by the existing periodic discrete scheme. |
| `CFDLean.Exec.E1.Interval.checkMuscl_sound` | E1I-M-2 | FVM | accepted | The executable limited Burgers checker proves the word-bound real prefix bounds. |
| `CFDLean.Exec.E1.Interval.musclScopeReason_none_iff` | E1I-M-3 | FVM | accepted | The case evidence scope is precisely uniform Burgers MUSCL. |
| `CFDLean.Exec.E1.Interval.checkedSqrt_encloses` | E1E-1 | FVM | accepted | Exact rational square checks imply inclusion of the real square root. |
| `CFDLean.Exec.E1.Interval.sqrtInterval_encloses` | E1E-1 | FVM | accepted | The dyadic square-root operation encloses the real square root. |
| `CFDLean.Exec.E1.Interval.evalSqrt_fits` | E1E-1 | FVM | accepted | The absorbing interval square-root callback refines real square root. |
| `CFDLean.Exec.E1.Interval.auditEulerState_sound` | E1E-1 | FVM | accepted | A successful state audit proves the density and pressure floors for every enclosed state. |
| `CFDLean.Exec.E1.Interval.eulerSpeed_fits` | E1E-1 | FVM | accepted | The interval face dissipation speed encloses the real Euler Rusanov speed. |
| `CFDLean.Exec.E1.Interval.firstOrderEuler_valid_irrelevant` | E1E-2 | FVM | accepted | The first-order uniform dispatch is independent of the validity callback. |
| `CFDLean.Exec.E1.Interval.unpackEuler_packEuler` | E1E-2 | FVM | accepted | Packing and unpacking preserves every conserved cell component. |
| `CFDLean.Exec.E1.Interval.packEuler_unpackEuler` | E1E-2 | FVM | accepted | A complete cell-major array of components round-trips exactly. |
| `CFDLean.Exec.E1.Interval.eulerScopeReason_none_iff` | E1E-3 | FVM | accepted | The resolved scope predicate selects uniform first-order Euler FE and SSPRK3. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.residual_balance` | MD-BURGERS-2D-C | FVM | accepted | Closed residual balance and conservation of the volume-weighted amount. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.step_balance` | MD-BURGERS-2D-C | FVM | accepted | Closed residual balance and conservation of the volume-weighted amount. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.ssp_balance` | MD-BURGERS-2D-C | FVM | accepted | Closed residual balance and conservation of the volume-weighted amount. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.traces_constant` | MD-BURGERS-2D-K | FVM | accepted | Constant traces and preservation under Forward Euler and SSP. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.residual_constant` | MD-BURGERS-2D-K | FVM | accepted | Constant traces and preservation under Forward Euler and SSP. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.step_constant` | MD-BURGERS-2D-K | FVM | accepted | Constant traces and preservation under Forward Euler and SSP. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.ssp_constant` | MD-BURGERS-2D-K | FVM | accepted | Constant traces and preservation under Forward Euler and SSP. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.traces_reindex` | MD-BURGERS-2D-R | FVM | accepted | Equivariance under independent cell and oriented-face relabeling. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.transfers_reindex` | MD-BURGERS-2D-R | FVM | accepted | Equivariance under independent cell and oriented-face relabeling. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.residual_reindex` | MD-BURGERS-2D-R | FVM | accepted | Equivariance under independent cell and oriented-face relabeling. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.step_reindex` | MD-BURGERS-2D-R | FVM | accepted | Equivariance under independent cell and oriented-face relabeling. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.ssp_reindex` | MD-BURGERS-2D-R | FVM | accepted | Equivariance under independent cell and oriented-face relabeling. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.tracesWith_zero` | MD-BURGERS-2D-Z | FVM | accepted | Explicit zero reconstruction factors recover first order. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.transfersWith_zero` | MD-BURGERS-2D-Z | FVM | accepted | Explicit zero reconstruction factors recover first order. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.residualWith_zero` | MD-BURGERS-2D-Z | FVM | accepted | Explicit zero reconstruction factors recover first order. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.traces_refine` | MD-BURGERS-2D-E | FVM | accepted | Pointwise indexed and exact-real correspondence. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.flux_refines` | MD-BURGERS-2D-E | FVM | accepted | Pointwise indexed and exact-real correspondence. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.transfers_refine` | MD-BURGERS-2D-E | FVM | accepted | Pointwise indexed and exact-real correspondence. |
| `CFDLean.Exec.Mesh2D.PeriodicBurgers.residual_refine` | MD-BURGERS-2D-E | FVM | accepted | Pointwise indexed and exact-real correspondence. |
| `CFDLean.Exec.E1.Restart.guard_contraction` | E1W-B-1 | FVM | accepted | A rational local guard proves contraction for the exact periodic Burgers Euler map. |
| `CFDLean.Exec.E1.Restart.local_ssprk3_contraction` | E1W-B-2 | FVM | accepted | Three checked stage rectangles give L¹ contraction for the Shu–Osher step. |
| `CFDLean.Exec.E1.Restart.exact_local_defect` | E1W-B-2 | FVM | accepted | The rational restart defect equals the corresponding exact-real L¹ discrepancy. |
| `CFDLean.Exec.E1.Restart.check_sound` | E1W-B-3 | FVM | accepted | Accepted traces bind native words and bound the weighted and per-cell error at each prefix. |
| `CFDLean.Exec.FV.liftCells_eq_withComponents_const` | KU2-L | FVM | accepted | The stored scalar lift equals the component lift with a constant reconstruction family. |
| `CFDLean.Exec.FV.lift_eq_withComponents_const` | KU2-L | FVM | accepted | The scalar incidence trace is the constant-family specialization of the component lift. |
| `CFDLean.Exec.FV.liftCells_get_eq_withComponents_const` | KU2-L | FVM | accepted | The stored trace lookup agrees with the constant-family component lift. |
| `CFDLean.Exec.FV.Indexed2D.incidenceFold_eq` | KU2-L | FVM | accepted | The shared ordered incidence fold agrees with the indexed interior and boundary folds. |
| `CFDLean.Exec.FV.Indexed2D.scatter_eqGeneric` | KU2-L | FVM | accepted | The shared signed scatter preserves the legacy interior and boundary order. |
| `CFDLean.Exec.FV.cellRateMaximum_eq_ok` | KU2-L | FVM | accepted | After face and cell validation, the checked scan reads the pure cell-rate maximum. |
| `CFDLean.Exec.FV.Fixed2D.transfers_eqGeneric` | KU2-E | FVM | accepted | The first-order shared lift gives the legacy interior and exterior transfer arrays. |
| `CFDLean.Exec.FV.Fixed2D.advance_eqGeneric` | KU2-E | FVM | accepted | The shared update with supplied transfers agrees with the indexed legacy advance. |
| `CFDLean.Exec.FV.Fixed2D.step_eqGeneric` | KU2-E | FVM | accepted | The shared first-order step agrees on cell values and both diagnostic transfer arrays. |
| `CFDLean.Exec.FV.Fixed2D.flux_eqGeneric` | KU2-E | FVM | accepted | The generic Rusanov transfer gives the legacy fixed Euler flux. |
| `CFDLean.Exec.FV.Fixed2D.eulerTransfer_eq_legacy` | KU2-E | FVM | accepted | The fixed Euler compatibility profile uses the legacy transfer. |
| `CFDLean.Exec.FV.Periodic2D.advance_eqGeneric` | KU2-E | FVM | accepted | The periodic indexed update preserves the legacy scatter and advance. |
| `CFDLean.Exec.FV.Periodic2D.burgersRadius_eq_cellRates` | C3-PER-RATE-BURGERS | FVM | candidate | Valid periodic Burgers face and cell data give the shared cell-rate maximum and its slot. |
| `CFDLean.Exec.Mesh2D.PeriodicMUSCL.advectionRate_eqGeneric` | KU2-E | FVM | accepted | Over the reals the oriented cell rate gives the legacy logical speed on sheared periodic cells. |
| `CFDLean.Exec.Mesh2D.PeriodicMUSCL.advectionMaximumRate_eqGeneric` | KU2-E | FVM | accepted | The exact-real periodic advection reduction returns the logical speed and first slot. |
| `CFDLean.Exec.FV.lift_scalar` | KU2-R | FVM | accepted | With the scalar coordinate view and accepted traces, lifting preserves scalar reconstruction. |
| `CFDLean.Exec.FV.Fixed2D.scalarStep_refines` | KU2-R | FVM | accepted | The shared scalar fixture step refines the exact-real geometry step. |
| `CFDLean.Exec.FV.Fixed2D.eulerStep_refines` | KU2-R | FVM | accepted | The shared Euler fixture step refines the exact-real fixed-mesh Euler step. |
| `CFDLean.Exec.FV.Fixed2D.advance_refines` | KU2-R | FVM | accepted | The shared indexed update refines the exact-real fixed-mesh update. |
| `CFDLean.Exec.FV.Fixed2D.advance_amount_balance` | KU2-R | FVM | accepted | The exact-real amount changes by the signed boundary transfer times the timestep. |
| `CFDLean.Exec.FV.Periodic2D.generatedVertices_refine` | KU2-R | FVM | accepted | Generated indexed vertices agree with the exact-real periodic geometry in vertex order. |
| `CFDLean.Exec.FV.Periodic2D.advectionForwardEuler_refines` | KU2-R | FVM | accepted | Periodic advection FE refines the exact-real reconstructed reference. |
| `CFDLean.Exec.FV.Periodic2D.advectionSSP_refines` | KU2-R | FVM | accepted | Both periodic advection SSP readouts refine the exact-real schedule. |
| `CFDLean.Exec.FV.Periodic2D.burgersForwardEuler_refines` | KU2-R | FVM | accepted | Periodic Burgers FE refines the exact-real reconstructed reference. |
| `CFDLean.Exec.FV.Periodic2D.burgersSSP_refines` | KU2-R | FVM | accepted | Both periodic Burgers SSP readouts refine the exact-real schedule. |
| `CFDLean.Exec.FV.Periodic2D.burgersForwardEulerWith_zero` | KU2-R | FVM | accepted | Over the reals zero supplied Burgers factors recover the first-order step. |
| `CFDLean.Exec.E1.real_shared_cell_bound` | U3-E1-B | FVM | accepted | The accepted E1 budget bounds the shared uniform Burgers step against its exact-real reference. |
| `CFDLean.Exec.E1.checkPropagation_shared_sound` | U3-E1P-B | FVM | accepted | The accepted trace records the shared Burgers successor words and bounds the exact-real discrepancy at every prefix. |
| `CFDLean.Exec.E1.SSPRK3.checkTrace_shared_sound` | U3-E1S-B | FVM | accepted | The accepted trace records all five shared SSPRK3 stage observations and bounds the exact-real discrepancy at every prefix. |
| `CFDLean.Exec.E1.E1M.checkSharedLimiterStep_sound` | U3-E1M-B | FVM | accepted | The shared periodic Burgers limiter checker binds output words and bounds per-cell arithmetic discrepancy. |
| `CFDLean.Exec.E1.Interval.checkSharedBurgers_sound` | U3-E1I-B-B | FVM | accepted | The shared Burgers interval checker binds native words and certifies the exact-real enclosure and every prefix bound. |
| `CFDLean.Exec.E1.Interval.Eval.fitsAdd` | KU5-A | FVM | accepted | Outward dyadic addition encloses the related real sum. |
| `CFDLean.Exec.E1.Interval.Eval.fitsSub` | KU5-A | FVM | accepted | Outward dyadic subtraction encloses the related real difference. |
| `CFDLean.Exec.E1.Interval.Eval.fitsMul` | KU5-A | FVM | accepted | Outward dyadic multiplication encloses the related real product. |
| `CFDLean.Exec.E1.Interval.Eval.fitsDiv` | KU5-A | FVM | accepted | Successful dyadic division encloses the related real quotient. |
| `CFDLean.Exec.E1.Interval.Eval.fitsNeg` | KU5-A | FVM | accepted | Outward dyadic negation encloses the related real negation. |
| `CFDLean.Exec.E1.Interval.Eval.fitsAbs` | KU5-A | FVM | accepted | Outward dyadic absolute value encloses the related real magnitude. |
| `CFDLean.Exec.E1.Interval.Eval.fitsMax` | KU5-A | FVM | accepted | The outward maximum hull encloses the related real maximum. |
| `CFDLean.Exec.E1.Interval.Eval.fitsConstant` | KU5-A | FVM | accepted | A rounded dyadic constant encloses its exact rational value. |
| `CFDLean.Exec.FV.lift_related` | KU5-L | FVM | accepted | Related reconstructed states are preserved at aligned incidence slots. |
| `CFDLean.Exec.FV.transfers_related` | KU5-L | FVM | accepted | Related oriented face data and flux witnesses yield related face transfers. |
| `CFDLean.Exec.FV.scatterSlots_related` | KU5-L | FVM | accepted | Scatter preserves an accumulator relation over an aligned face order. |
| `CFDLean.Exec.FV.volume_related` | KU5-L | FVM | accepted | The volume action preserves the relation on related residual data. |
| `CFDLean.Exec.FV.advanceFE_related` | KU5-L | FVM | accepted | Related residual, mass, scaling and state operations preserve the FE relation. |
| `CFDLean.Exec.FV.advanceUniformScalar_related` | KU5-L | FVM | accepted | The uniform scalar FE arithmetic preserves the relation in legacy operation order. |
| `CFDLean.Exec.FV.evaluateTableau_related` | KU5-L | FVM | accepted | Aligned FE and blend actions preserve the relation on every labelled tableau slot. |
| `CFDLean.Exec.E1.Interval.uniformBurgersFirstOrder_related` | KU5-L | FVM | accepted | The generic FV relations yield inclusion for the uniform first-order Burgers FE step. |
| `CFDLean.Exec.E1.Interval.uniformBurgersSSPRK3_related` | KU5-L | FVM | accepted | The labelled tableau relation yields interval inclusion for the SSPRK3 Burgers step. |
| `CFDLean.Exec.E1.Interval.directBurgersAdapter_sound` | KU5-D | FVM | accepted | A successful direct interval stage composition encloses the shared exact Burgers transition. |
| `CFDLean.Exec.E1.Interval.checkDirectBurgers_sound` | KU5-D | FVM | accepted | The direct Burgers checker certifies the initial enclosure and every observed prefix bound. |
| `CFDLean.Exec.FV.evaluateTableau_except_related` | KU5-L | FVM | accepted | A successful audited tableau relates all labelled slots to the pure reference. |
| `CFDLean.Exec.E1.Interval.periodicBurgersReconstruction_related` | KU5-L | FVM | accepted | Related reconstructed periodic traces yield related uniform Burgers updates. |
| `CFDLean.Exec.E1.Interval.auditedMusclFE_related` | KU5-L | FVM | accepted | A successful limiter audit and related inputs yield related shared MUSCL Euler states. |
| `CFDLean.Exec.E1.Interval.directAuditedMusclStep_fits` | KU5-L | FVM | accepted | The audited MUSCL tableau preserves enclosure on successful FE, SSPRK2 and SSPRK3 steps. |
| `CFDLean.Exec.E1.Interval.directMusclAdapter_sound` | KU5-D | FVM | accepted | Successful direct MUSCL evaluation encloses the qualified shared exact transition. |
| `CFDLean.Exec.E1.Interval.checkDirectMuscl_sound` | KU5-D | FVM | accepted | The direct MUSCL checker certifies the initial enclosure and every observed prefix bound. |
| `CFDLean.Exec.E1.Interval.directAuditedMusclStep_eq` | KU5-P | FVM | accepted | The direct audited schedule preserves the complete result and first audit error. |
| `CFDLean.Exec.E1.Interval.directMusclAdapter_eq` | KU5-P | FVM | accepted | The direct MUSCL adapter and accepted reference return equal native and interval results. |
| `CFDLean.Exec.E1.Interval.checkDirectMuscl_eq` | KU5-P | FVM | accepted | The direct MUSCL checker returns the same ordered summaries or first rejection as the reference. |
| `CFDLean.Exec.E1.Interval.sharedAuditedStep_eq` | U3-E1I-M-A | FVM | accepted | Shared tableau execution preserves the complete audited limiter result. |
| `CFDLean.Exec.E1.Interval.sharedAuditedStep_fits` | U3-E1I-M-F | FVM | accepted | The shared audited limiter schedule encloses the same exact-real step. |
| `CFDLean.Exec.E1.Interval.checkSharedMuscl_sound` | U3-E1I-M-B | FVM | accepted | Accepted shared MUSCL traces bind native words and bound the exact-real discrepancy at every prefix. |
| `CFDLean.Exec.E1.Interval.sharedEulerStage_admissible` | U3-E1E-D | FVM | accepted | A successful shared Euler stage certifies the original density and pressure floors. |
| `CFDLean.Exec.E1.Interval.sharedAuditedEulerStep_fits` | U3-E1E-F | FVM | accepted | The shared audited Euler schedule encloses the same exact-real step. |
| `CFDLean.Exec.E1.Interval.checkSharedEuler_sound` | U3-E1E-B | FVM | accepted | Accepted shared Euler traces bind native words and bound the exact-real component discrepancies at every prefix. |
| `CFDLean.Exec.E1.Restart.sharedNativeStages_eq` | U3-E1W-B-N | FVM | accepted | The shared FE and SSPRK3 native schedules preserve the complete ordered stage observations. |
| `CFDLean.Exec.E1.Restart.sharedRatStep_eq` | U3-E1W-B-R | FVM | accepted | The shared schedule reproduces the ideal rational FE and SSPRK3 steps. |
| `CFDLean.Exec.E1.Restart.checkShared_eq` | U3-E1W-B-E | FVM | accepted | The shared restart checker preserves the complete dependent result and first rejection. |
| `CFDLean.Exec.RestartRadius.advance_sound` | KU5-R | FVM | accepted | Norm conversion, stability and outward local defects bound the next restart radius. |
| `CFDLean.Exec.E1.Restart.checkRestart_sound` | KU5-R | FVM | accepted | The qualified restart checker certifies ordered native stage words and exact weighted and per-cell bounds. |
| `CFDLean.Exec.E1.Restart.checkRestart_eq` | KU5-P | FVM | accepted | The restart checker preserves the dependent result and first rejection of the legacy reference. |
| `CFDLean.Exec.E1.Restart.checkShared_sound` | U3-E1W-B-B | FVM | accepted | Accepted shared restart reports retain the exact weighted L1 prefix and per-cell bounds. |
| `CFDLean.Exec.E1.Shadow.floorPoint_bounds` | KU5-A | method-free | accepted | Signed floor gives the two adjacent fixed-grid bounds. |
| `CFDLean.Exec.E1.Shadow.floorPoint_decode` | KU5-A | method-free | accepted | An exactly decoded grid point is fixed by signed floor. |
| `CFDLean.Exec.E1.Shadow.checkedSign_agrees` | KU5-A | method-free | accepted | Every real in the checked enclosure agrees with the successful sign decision. |
| `CFDLean.Exec.E1.Shadow.produce_uses_shared_tableau` | KU5-A | FVM | accepted | Successful grid production follows the shared indexed FV step and tableau. |
| `CFDLean.Exec.E1.Shadow.check_sound` | KU5-S | FVM | accepted | The accepted checker bounds the exact discrete prefix from the supplied centers and validated native words. |
| `CFDLean.Exec.E1.Interval.Qualification.scalarCoefficients_fit` | KU5-A | method-free | accepted | The dyadic backend encloses its shared scalar coefficients. |
| `CFDLean.Exec.E1.Interval.Qualification.checkedField_encloses` | KU5-A | FVM | accepted | Successful collection gives an actual enclosing interval at each indexed cell. |
| `CFDLean.Exec.E1.Interval.Qualification.traces_related` | KU5-L | FVM | accepted | Indexed first-order scalar traces preserve the interval relation. |
| `CFDLean.Exec.E1.Interval.Qualification.faceTransfers_related` | KU5-L | FVM | accepted | Interior and tagged exterior scalar transfers preserve interval inclusion. |
| `CFDLean.Exec.E1.Interval.Qualification.residual_related` | KU5-L | FVM | accepted | Ordered scattering relates each interval residual to its real counterpart. |
| `CFDLean.Exec.E1.Interval.Qualification.mass_related` | KU5-L | FVM | accepted | Positive-measure views give related inverse-mass actions. |
| `CFDLean.Exec.E1.Interval.Qualification.euler_related` | KU5-L | FVM | accepted | The generic Forward Euler path preserves the scalar enclosure relation. |
| `CFDLean.Exec.E1.Interval.Qualification.checkedEuler_related` | KU5-L | FVM | accepted | Successful checked Forward Euler relates the collected interval field to the real step. |
| `CFDLean.Exec.E1.Interval.Qualification.slots_related` | KU5-L | FVM | accepted | The shared FE and SSPRK3 evaluator relates each successful labelled slot. |
| `CFDLean.Exec.E1.Interval.sharedEulerStep_compiled` | E1E-SHARED-COST | FVM | accepted | The compiled shared Euler schedule stores each stage without changing its result. |
| `CFDLean.Exec.FV.Contracts.rusanov_zero` | C1-FACE | FVM | accepted | At zero face speed the executed transfer equals the central physical flux. |
| `CFDLean.Exec.FV.Contracts.rusanov_face` | C1-FACE | FVM | accepted | The same executed Rusanov transfer supplies the left and right bar-state corrections. |
| `CFDLean.Exec.FV.Contracts.rusanov_reverse` | C1-FACE | FVM | accepted | Reversing the orientation and exchanging traces negates the transfer under odd physical flux and symmetric speed. |
| `CFDLean.Exec.FV.Contracts.advance_firstOrder` | C1-FE | FVM | accepted | The selected first-order traces give the two-neighbour update of the assembled periodic step. |
| `CFDLean.Exec.FV.Contracts.advance_mem_of_decomposition` | C1-FE | FVM | accepted | A convex decomposition with nonnegative unit-sum weights places the actual updated cell in the domain. |
| `CFDLean.Exec.FV.Contracts.advance_rusanov_mem` | C1-FE, BLK-RECOVER | FVM | accepted | The two incident bar states and the local face-sum CFL preserve a convex domain for the periodic Rusanov update. |
| `CFDLean.Exec.FV.Contracts.burgers_bounds` | C1-B | FVM | accepted | The selected periodic Burgers step preserves the old interval under the non-strict per-interface CFL. |
| `CFDLean.Exec.FV.Contracts.burgers_step_bounds` | C1-B | FVM | accepted | The shared update recovers the original ZMod Burgers bounds with the accepted quantified type. |
| `CFDLean.Exec.FV.Contracts.burgers_profile_eq` | C1-B | FVM | accepted | The real uniform driver profile and the unit-area canonical update agree on every sampled periodic field. |
| `CFDLean.Exec.FV.Contracts.burgers_balance` | C1-BAL | FVM | accepted | The selected Burgers update preserves the volume-weighted state and its linear observations. |
| `CFDLean.Exec.FV.Contracts.euler_split_update` | C1-E | FVM | accepted | The actual real Euler step splits into the center, incoming positive and outgoing negative flux states. |
| `CFDLean.Exec.FV.Contracts.euler_admissible` | C1-E, BLK-RECOVER | FVM | accepted | Strict Euler admissibility survives the selected first-order FV update under the adjacent-rate CFL with factor two. |
| `CFDLean.Exec.FV.Contracts.euler_step_admissible` | C1-E | FVM | accepted | The shared update recovers the accepted FVP-P statement on conservative states and the periodic ZMod grid. |
| `CFDLean.Exec.FV.Contracts.euler_profile_eq` | C1-E | FVM | accepted | The canonical exact-real update agrees with the existing first-order Euler profile on admissible sampled states. |
| `CFDLean.Exec.FV.Contracts.euler_balance` | C1-BAL | FVM | accepted | The selected Euler update preserves the volume-weighted state and every linear component observation. |
| `CFDLean.Exec.FV.Contracts.ssprk2_mem` | C1-SSP, BLK-RECOVER | FVM | accepted | The autonomous SSPRK2 tableau preserves a convex domain when the FE condition holds at both actual inputs. |
| `CFDLean.Exec.FV.Contracts.ssprk3_mem` | C1-SSP, BLK-RECOVER | FVM | accepted | The autonomous SSPRK3 tableau preserves a convex domain when the FE condition also holds at the blended third input. |
| `CFDLean.Exec.FV.Contracts.euler_ssprk2_admissible` | C1-SSP | FVM | accepted | The selected real Euler periodic SSPRK2 update preserves strict admissibility with both local CFL checks. |
| `CFDLean.Exec.FV.Contracts.euler_ssprk3_admissible` | C1-SSP | FVM | accepted | The selected real Euler periodic SSPRK3 update preserves strict admissibility with three recomputed local CFL checks. |
| `CFDLean.Exec.FV.Contracts.euler_minmod_selected` | C1b-TRACE | FVM | accepted | The guarded canonical Euler minmod trace equals the selected FVT side on a uniform line. |
| `CFDLean.Exec.FV.Contracts.euler_minmod_profile_pair` | C1b-TRACE | FVM | accepted | The uniform FV1D Euler minmod profile returns the FVT selected pair. |
| `CFDLean.Exec.FV.Contracts.euler_minmod_trace_domain` | C1b-TRACE | FVM | accepted | Both canonical Euler minmod traces of an admissible mean are admissible and average to that mean. |
| `CFDLean.Exec.FV.Contracts.euler_minmod_profile_domain` | C1b-TRACE | FVM | accepted | Both uniform FV1D Euler minmod traces of an admissible mean are admissible and average to that mean. |
| `CFDLean.Exec.FV.Contracts.advance_reconstructed_cell` | C1b-UPDATE | FVM | accepted | The executed periodic scatter uses the four selected traces on the two external faces. |
| `CFDLean.Exec.FV.Contracts.advance_reconstructed_halves` | C1b-UPDATE | FVM | accepted | Two half-width updates with one common internal transfer give exactly the assembled mean update. |
| `CFDLean.Exec.FV.Contracts.advance_reconstructed_mem` | C1b-UPDATE, BLK-HO-RECOVER | FVM | accepted | A convex domain contains the reconstructed mean update when it contains both subcell updates. |
| `CFDLean.Exec.FV.Contracts.euler_minmod_step_profile` | C1b-E | FVM | accepted | The canonical real Euler minmod update agrees in every cell with the uniform FV1D driver profile. |
| `CFDLean.Exec.FV.Contracts.euler_minmod_admissible` | C1b-E | FVM | accepted | The two CFL bounds on selected traces imply strict updated Euler admissibility via C1 on the doubled line. |
| `CFDLean.Exec.FV.Contracts.euler_minmod_profile_admissible` | C1b-E | FVM | accepted | Every updated mean of the uniform FV1D Euler minmod profile has strictly positive density and pressure under the two half-cell CFLs. |
| `CFDLean.Exec.FV.Contracts.uniform_muscl_profile` | C1b-TVD | FVM | accepted | The shared uniform Burgers MUSCL output samples the accepted periodic Rusanov step. |
| `CFDLean.Exec.FV.Contracts.graded_muscl_profile` | C1b-TVD | FVM | accepted | The graded shared Burgers profile samples the accepted nonuniform step with its selected limiter. |
| `CFDLean.Exec.FV.Contracts.uniform_muscl_stable` | C1b-TVD | FVM | accepted | A proved slope bound and uniform CFL imply array interval preservation and non-increasing total variation. |
| `CFDLean.Exec.FV.Contracts.graded_muscl_stable` | C1b-TVD | FVM | accepted | A proved slope bound, graded mesh ratio and cell CFL imply array interval preservation and non-increasing total variation. |
| `CFDLean.Exec.FV.Contracts.uniform_minmod_stable` | C1b-TVD | FVM | accepted | Uniform minmod at θ = 1 preserves the array bounds and total variation inequality under the factor-six CFL. |
| `CFDLean.Exec.FV.Contracts.graded_minmod_stable` | C1b-TVD | FVM | accepted | On positive graded widths the minmod slope at θ = 1 preserves array bounds and the total variation inequality under the factor-eight CFL. |
| `CFDLean.Exec.FV.Contracts.indexed_step_balance` | C1g-BAL | FVM | accepted | The volume-weighted state change equals the loss returned on the boundary of the executed indexed step. |
| `CFDLean.Exec.FV.Contracts.indexed_stored_balance` | C1g-BAL | FVM | accepted | Materializing a round-tripping state representation preserves the full indexed boundary balance. |
| `CFDLean.Exec.FV.Contracts.indexed_observable_balance` | C1g-BAL | FVM | accepted | Every real linear state observable inherits the boundary balance of the executed indexed step. |
| `CFDLean.Exec.FV.Contracts.indexed_euler_component_balance` | C1g-BAL | FVM | accepted | Each of the four stored Euler components balances its own realized boundary transfers. |
| `CFDLean.Exec.FV.Contracts.periodic2d_step_balance` | C1g-PER | FVM | accepted | Volume is conserved by the full scalar periodic step for arbitrary reconstruction, seam data and numerical transfer. |
| `CFDLean.Exec.FV.Contracts.generated_volume_positive` | C1g-PER | FVM | accepted | Every cell on the generated rectangular or sheared periodic mesh has strictly positive volume. |
| `CFDLean.Exec.FV.Contracts.generated_metric_closed` | C1g-PER | FVM | accepted | The signed sum of the actual generated indexed area vectors vanishes at each periodic cell. |
| `CFDLean.Exec.FV.Contracts.periodic2d_advection_balance` | C1g-PER | FVM | accepted | Periodic advection conserves weighted amount for the selected real upwind and reconstruction paths. |
| `CFDLean.Exec.FV.Contracts.periodic2d_burgers_balance` | C1g-PER | FVM | accepted | Periodic Burgers conserves weighted amount on the selected real Rusanov arithmetic profile. |
| `CFDLean.Exec.FV.Instances.burgersDiagonalTransfer_apply` | C1g-PER | FVM | accepted | The periodic Burgers transfer uses the projected average physical flux minus the half-speed jump. |
| `CFDLean.Exec.FV.Contracts.indexed_advection_boundary` | C1g-BC | FVM | accepted | The returned boundary transfer selects the owner or its own indexed exterior value according to the outward integrated speed. |
| `CFDLean.Exec.FV.Contracts.indexed_advection_constant` | C1g-BC | FVM | accepted | Signed area closure at a cell preserves its constant mean on the full real indexed advection step with matching exterior states. |
| `CFDLean.Exec.FV.Contracts.Certification.witness_mem` | C2m-PATH | FVM | accepted | Enumeration includes every typed witness for the selected binary64 FV1D path. |
| `CFDLean.Exec.FV.Contracts.Certification.available_iff` | C2m-PATH | FVM | accepted | Each available method family is witnessed on that exact path, and every witnessed family is available. |
| `CFDLean.Exec.FV.Contracts.Certification.available_nodup` | C2m-PATH | FVM | accepted | A resolved path lists each matching C2m family at most once. |
| `CFDLean.Exec.FV.Contracts.Certification.unavailableReason_none_iff` | C2m-PATH | FVM | accepted | The unavailability reason is absent exactly when a typed witness for that family exists. |
| `CFDLean.Exec.FV.Contracts.Certification.Witness.checker_sound` | C2m-PATH | FVM | accepted | Every selected witness carries the full conditional soundness theorem specialized to its method and resolved numerical parameters. |
| `CFDLean.Exec.FV.Contracts.Certification.firstOrder_reference` | C2m-REF | FVM | accepted | First-order Burgers dyadic and shadow one-step exact references agree under the finite array representation. |
| `CFDLean.Exec.FV.Contracts.Certification.firstOrder_prefix_reference` | C2m-REF | FVM | accepted | Dyadic and shadow references agree for any finite list of decoded timesteps. |
| `CFDLean.Exec.FV.Contracts.Certification.firstOrder_prefix_size` | C2m-REF | FVM | accepted | The common exact discrete path preserves its initial cell count. |
| `CFDLean.Exec.FV.Contracts.Certification.firstOrder_step_dispatch` | C2m-REF | FVM | accepted | The polymorphic first-order checker step equals the selected uniform Burgers dispatch. |
| `CFDLean.Exec.FV.Contracts.Certification.firstOrder_native_dispatch` | C2m-REF | FVM | accepted | The uniform Burgers native interval step equals the observed driver step at the selected time method. |
| `CFDLean.Exec.FV.Contracts.Certification.muscl_native_dispatch` | C2m-REF | FVM | accepted | The direct MUSCL native adapter equals the actual uniform Burgers driver step with its selected limiter. |
| `CFDLean.Exec.FV.Contracts.Certification.muscl_real_dispatch` | C2m-REF | FVM | accepted | The MUSCL interval exact reference uses the uniform Burgers dispatch with that limiter and integrator. |
| `CFDLean.Exec.FV.Contracts.Certification.euler_real_dispatch` | C2m-REF | FVM | accepted | The packed Euler reference is the uniform first-order real driver scheme under its actual validity callback. |
| `CFDLean.Exec.FV.Contracts.Certification.euler_native_dispatch` | C2m-REF | FVM | accepted | The Euler native interval adapter equals the packed production-driver step with the actual validity callback. |
| `CFDLean.Exec.FV.Contracts.Certification.checkDyadic_sound` | C2m-INT | FVM | accepted | A successful selected interval checker binds the decoded parameters, initial words, prefix zero and sound trace. |
| `CFDLean.Exec.FV.Contracts.Certification.report_at_prefix` | C2m-INT | FVM | accepted | At each positive prefix of an accepted interval trace the reported enclosure width and componentwise error bound hold on the decoded trajectory. |
| `CFDLean.Exec.FV.Contracts.Certification.weightedL1_of_componentwise` | C2m-NORM | FVM | accepted | The weighted L1 error is bounded by the common componentwise error times the width and cell count. |
| `CFDLean.Exec.FV.Contracts.Certification.firstOrder_weighted_prefix` | C2m-NORM | FVM | accepted | Each accepted first-order Burgers prefix bounds the native weighted L1 error at the same decoded timestep schedule. |
| `CFDLean.Exec.FV.Contracts.Certification.decoded_shadow_reference` | C2m-REF | FVM | accepted | Decoding the actual prefix timestep words yields precisely the indexed Burgers shadow reference trajectory, including decoder failure. |
| `CFDLean.Exec.FV.Contracts.Certification.euler_packed_component` | C2m-REF | FVM | accepted | Every packed Euler word at index 3i+k equals conserved component k of cell i. |
| `CFDLean.Exec.FV.Contracts.Certification.euler_run_packing` | C2m-REF | FVM | accepted | An accepted Euler run has exact packing round trips for the initial words, decoded real start and every observed output. |
| `CFDLean.Exec.FV.Contracts.Certification.firstOrder_real_dispatch` | C2m-REF | FVM | accepted | The first-order Burgers exact reference equals the real uniform driver scheme with the selected integrator. |
| `CFDLean.Exec.FV.Contracts.Certification.Covers.report_at_prefix` | C2m-INT | FVM | accepted | The full report list links each positive prefix to its exact trajectory, observed words and checked component bounds. |
| `CFDLean.Exec.FV.Contracts.Certification.Covers.initial_weighted` | C2m-NORM | FVM | accepted | The zero-prefix report has zero weighted error relative to the exact decoding of the observed initial words. |
| `CFDLean.Exec.FV.Contracts.Certification.reconstructed_output` | C2m-REF | FVM | accepted | The final reconstructed Burgers stage is the production step at the actual saved input and timestep. |
| `CFDLean.Exec.FV.Contracts.Certification.CheckedShadowRun.trace_sound` | C2m-SHADOW | FVM | accepted | For the accepted weighted L1 norm, the checker proves the prefix recurrence on stages bound to every saved word. |
| `CFDLean.Exec.FV.Contracts.Certification.CheckedShadowRun.initial_weighted` | C2m-SHADOW | FVM | accepted | The initial checker report bounds weighted L1 error on the decoded initial frame and respects the requested budget. |
| `CFDLean.Exec.FV.Contracts.Certification.CheckedShadowRun.weighted_prefix` | C2m-SHADOW | FVM | accepted | Each positive report bounds weighted L1 error on the observed output at its callback number and decoded timetable. |
| `CFDLean.Exec.FV.Contracts.Certification.IssuedDyadic.serialized_sound` | C2m-RUN | FVM | accepted | Every serialized interval row comes from the successful selected checker with its corresponding dyadic coverage. |
| `CFDLean.Exec.FV.Contracts.Certification.CheckedShadowRun.serialized_sound` | C2m-RUN | FVM | accepted | Every serialized shadow row uses the actual prefix of a successful weighted L1 checker run. |
| `CFDLean.Exec.FV.Contracts.Certification.IssuedDyadic.serialized_weighted_prefix` | C2m-RUN | FVM | accepted | At every positive Burgers prefix the exact rational weighted L1 field bounds the decoded trajectory error on the original cell count. |
| `CFDLean.Exec.FV.Contracts.uniformBurgersSchedule_refines` | C3-UNIFORM | FVM | candidate | Every supported time schedule for uniform first-order Burgers refines its exact-real periodic Rusanov evolution. |
| `CFDLean.Exec.FV.Contracts.run_uniformBurgersSchedule_stable` | C3-UNIFORM | FVM | candidate | At each prefix, the shared Burgers schedule preserves the initial cell bounds and does not increase total variation under the proved CFL restriction. |
| `CFDLean.Exec.FV.Contracts.run_uniformBurgersSchedule_sum` | C3-UNIFORM | FVM | candidate | Repeated shared uniform Burgers steps preserve the cell sum with a nonzero cell width. |
| `CFDLean.Exec.FV.Contracts.uniformBurgersSchedule_size` | C3-UNIFORM | FVM | candidate | The shared uniform Burgers schedule preserves the number of cells. |
| `CFDLean.Exec.FV1D.burgersStep_shared_dispatch` | U-I | FVM | accepted | Uniform Burgers selectors dispatch exactly to the selected shared schedule. |
| `CFDLean.Exec.FV1D.burgers_stepArray_eq_shared` | FVA-B | FVM | accepted | The real one-dimensional Burgers array step equals the shared uniform Burgers schedule step. |
| `CFDLean.Exec.FV1D.burgers_stepArray_refines` | FVA-B | FVM | accepted | The real one-dimensional Burgers array step returns the samples of the periodic Rusanov step. |
| `CFDLean.Exec.FV.Contracts.Blocks.scatter_eq_signedSum` | BLK-LOCAL | FVM | accepted | Scatter sums the signed occurrences in the same contribution index used by closure and the CFL. |
| `CFDLean.Exec.FV.Contracts.Blocks.firstOrder_decomposition` | BLK-LOCAL | FVM | accepted | The local CFL gives a unit-sum decomposition of the shared first-order step with nonnegative weights. |
| `CFDLean.Exec.FV.Contracts.Blocks.firstOrder_cell_mem` | BLK-LOCAL | FVM | accepted | Actual face witnesses and local physical-flux cancellation give invariant-domain membership in one cell. |
| `CFDLean.Exec.FV.Contracts.Blocks.periodic_scatter_agrees` | BLK-LOCAL | FVM | accepted | The periodic gather agrees with the signed occurrence sum. |
| `CFDLean.Exec.FV.Contracts.Blocks.indexed_scatter_agrees` | BLK-LOCAL | FVM | accepted | The indexed face fold agrees with the signed occurrence sum. |
| `CFDLean.Exec.FV.Contracts.Blocks.firstOrder_mem` | BLK-FE | FVM | accepted | The four spatial block contracts and the local CFL in every cell preserve a convex invariant domain. |
| `CFDLean.Exec.FV.Contracts.Blocks.cellRateSums_eq_contrib` | BLK-FE | FVM | accepted | The executable cell rate reduction uses the same oriented face occurrences as the first-order CFL. |
| `CFDLean.Exec.FV.Contracts.Blocks.fixedExterior_contract` | BLK-INST | FVM | accepted | Fixed exterior values in the admissible set meet the exterior trace contract. |
| `CFDLean.Exec.FV.Contracts.Blocks.ownerExterior_contract` | BLK-INST | FVM | accepted | The real owner-trace rule meets the exterior trace contract. |
| `CFDLean.Exec.FV.Contracts.Blocks.indexed_ownerPair_eq` | BLK-INST | FVM | accepted | The real owner-trace rule supplies the same first-order face pair as the indexed owner-mean vector. |
| `CFDLean.Exec.FV.Contracts.Blocks.indexedEuler_firstOrderStep_eq` | BLK-RECOVER | FVM | accepted | The shared first-order step agrees with the indexed Euler step with fixed exterior data. |
| `CFDLean.Exec.FV.Contracts.Blocks.indexedEuler_fixed_mem` | BLK-RECOVER | FVM | accepted | The indexed Euler step preserves strict admissibility with fixed admissible exterior data and the split CFL. |
| `CFDLean.Exec.FV.Contracts.Blocks.indexedEuler_owner_mem` | BLK-RECOVER | FVM | accepted | The indexed Euler step preserves strict admissibility with copied owner means and the split CFL. |
| `CFDLean.Exec.FV.Contracts.Blocks.indexedEuler_step_mem` | BLK-RECOVER | FVM | accepted | The compatibility step preserves strict admissibility with fixed exterior data and the split CFL. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.signals_eq` | BLK-HLLX-KERNEL | FVM | accepted | The shared Davis signals specialize to the accepted real signal pair. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.line_refines` | BLK-HLLX-REFINE | FVM | accepted | The shared line transfer and rate specialize to their accepted real definitions. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.diagonal_refines` | BLK-HLLX-REFINE | FVM | accepted | The shared diagonal transfer and rate specialize to their accepted real definitions. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.cellRates_eq_sum` | BLK-HLLX-PATH | FVM | accepted | Unit normalization divides the occurrence-counted face sum by the cell measure. |
| `CFDLean.Exec.FV.Contracts.Blocks.indexed_firstOrderStep_eq` | BLK-HLLX-DRIVER | FVM | accepted | The shared stored first-order indexed update agrees with the real contract step. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.periodic_line_step_eq` | BLK-HLLX-DRIVER | FVM | accepted | The canonical stored periodic Burgers HLL update agrees with the real contract step. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.periodic_grid_step_eq` | BLK-HLLX-DRIVER | FVM | accepted | The stored update on the generated periodic grid is the contracted real FE step with owner exterior. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.diagonal_checkedRate_eq` | BLK-HLLX-DRIVER | FVM | accepted | The selected indexed Burgers Rusanov rate over the reals equals the diagonal contract rate. |
| `CFDLean.Exec.FV.Contracts.Blocks.HLLX.periodic_grid_blend_eq` | BLK-HLLX-DRIVER | FVM | accepted | The stored periodic Burgers blend agrees cellwise with the exact-real interpreter. |
| `CFDLean.Exec.FV.Contracts.Blocks.sum_externalOccurrences` | BLK-HO-RECON | FVM | accepted | The external quadrature sum counts each oriented scatter occurrence with all of its quadrature points. |
| `CFDLean.Exec.FV.Contracts.Blocks.subcell_residual_sum` | BLK-HO-LOCAL | FVM | accepted | The sum of subcell residuals counts the exterior quadrature transfers and cancels all auxiliary transfers. |
| `CFDLean.Exec.FV.Contracts.Blocks.subcell_residual_zero` | BLK-HO-LOCAL | FVM | accepted | The residual of an unused sample vanishes independently of the flux. |
| `CFDLean.Exec.FV.Contracts.Blocks.limited_midpoints_mem` | BLK-HO-MUSCL | FVM | accepted | The actual linear periodic 1D and Cartesian 2D MUSCL traces give the weighted mean identity. The specified scalar slope limiters and Barth–Jespersen satisfy the interval-trace bounds under the stated mesh and neighboring-data hypotheses. |
| `CFDLean.Exec.FV.Contracts.Blocks.uniform_muscl_midpoints` | BLK-HO-MUSCL | FVM | accepted | The actual linear periodic 1D and Cartesian 2D MUSCL traces give the weighted mean identity. The specified scalar slope limiters and Barth–Jespersen satisfy the interval-trace bounds under the stated mesh and neighboring-data hypotheses. |
| `CFDLean.Exec.FV.Contracts.Blocks.uniform_muscl_mean` | BLK-HO-MUSCL | FVM | accepted | The actual linear periodic 1D and Cartesian 2D MUSCL traces give the weighted mean identity. The specified scalar slope limiters and Barth–Jespersen satisfy the interval-trace bounds under the stated mesh and neighboring-data hypotheses. |
| `CFDLean.Exec.FV.Contracts.Blocks.uniform_muscl_trace_mem` | BLK-HO-MUSCL | FVM | accepted | The actual linear periodic 1D and Cartesian 2D MUSCL traces give the weighted mean identity. The specified scalar slope limiters and Barth–Jespersen satisfy the interval-trace bounds under the stated mesh and neighboring-data hypotheses. |
| `CFDLean.Exec.FV.Contracts.Blocks.directional_muscl_midpoints` | BLK-HO-MUSCL | FVM | accepted | The actual linear periodic 1D and Cartesian 2D MUSCL traces give the weighted mean identity. The specified scalar slope limiters and Barth–Jespersen satisfy the interval-trace bounds under the stated mesh and neighboring-data hypotheses. |
| `CFDLean.Exec.FV.Contracts.Blocks.directional_muscl_mean` | BLK-HO-MUSCL | FVM | accepted | The actual linear periodic 1D and Cartesian 2D MUSCL traces give the weighted mean identity. The specified scalar slope limiters and Barth–Jespersen satisfy the interval-trace bounds under the stated mesh and neighboring-data hypotheses. |
| `CFDLean.Exec.FV.Contracts.Blocks.directional_muscl_trace_mem` | BLK-HO-MUSCL | FVM | accepted | The actual linear periodic 1D and Cartesian 2D MUSCL traces give the weighted mean identity. The specified scalar slope limiters and Barth–Jespersen satisfy the interval-trace bounds under the stated mesh and neighboring-data hypotheses. |
| `CFDLean.Exec.FV.Contracts.Blocks.cartesian_barth_jespersen_trace_bounds` | BLK-HO-MUSCL | FVM | accepted | The actual linear periodic 1D and Cartesian 2D MUSCL traces give the weighted mean identity. The specified scalar slope limiters and Barth–Jespersen satisfy the interval-trace bounds under the stated mesh and neighboring-data hypotheses. |
| `CFDLean.Exec.FV.Contracts.Blocks.cartesian_barth_jespersen_mean` | BLK-HO-MUSCL | FVM | accepted | The actual linear periodic 1D and Cartesian 2D MUSCL traces give the weighted mean identity. The specified scalar slope limiters and Barth–Jespersen satisfy the interval-trace bounds under the stated mesh and neighboring-data hypotheses. |
| `CFDLean.Exec.FV.Contracts.Blocks.reconstructedTransfer_point` | BLK-HO-MUSCL | FVM | accepted | The actual linear periodic 1D and Cartesian 2D MUSCL traces give the weighted mean identity. The specified scalar slope limiters and Barth–Jespersen satisfy the interval-trace bounds under the stated mesh and neighboring-data hypotheses. |
| `CFDLean.Exec.FV.Contracts.Blocks.lobatto_mean` | BLK-HO-WENO | FVM | accepted | The evaluated Burgers WENO boundary traces and Gauss–Lobatto interior samples have the stated quadrature mean. A single cellwise Zhang–Shu factor preserves that mean and puts all samples in the interval. |
| `CFDLean.Exec.FV.Contracts.Blocks.transverse_quadrature_mean` | BLK-HO-WENO | FVM | accepted | The evaluated Burgers WENO boundary traces and Gauss–Lobatto interior samples have the stated quadrature mean. A single cellwise Zhang–Shu factor preserves that mean and puts all samples in the interval. |
| `CFDLean.Exec.FV.Contracts.Blocks.transverse_lineMeans_mean` | BLK-HO-WENO | FVM | accepted | The evaluated Burgers WENO boundary traces and Gauss–Lobatto interior samples have the stated quadrature mean. A single cellwise Zhang–Shu factor preserves that mean and puts all samples in the interval. |
| `CFDLean.Exec.FV.Contracts.Blocks.cartesian_lobatto_mean` | BLK-HO-WENO | FVM | accepted | The evaluated Burgers WENO boundary traces and Gauss–Lobatto interior samples have the stated quadrature mean. A single cellwise Zhang–Shu factor preserves that mean and puts all samples in the interval. |
| `CFDLean.Exec.FV.Contracts.Blocks.scaleFactor_eq_min` | BLK-HO-WENO | FVM | accepted | The evaluated Burgers WENO boundary traces and Gauss–Lobatto interior samples have the stated quadrature mean. A single cellwise Zhang–Shu factor preserves that mean and puts all samples in the interval. |
| `CFDLean.Exec.FV.Contracts.Blocks.scaled_sample_mem` | BLK-HO-WENO | FVM | accepted | The evaluated Burgers WENO boundary traces and Gauss–Lobatto interior samples have the stated quadrature mean. A single cellwise Zhang–Shu factor preserves that mean and puts all samples in the interval. |
| `CFDLean.Exec.FV.Contracts.Blocks.scaled_samples_mean` | BLK-HO-WENO | FVM | accepted | The evaluated Burgers WENO boundary traces and Gauss–Lobatto interior samples have the stated quadrature mean. A single cellwise Zhang–Shu factor preserves that mean and puts all samples in the interval. |
| `CFDLean.Exec.FV.Contracts.Blocks.reconstructedTransfer_gauss` | BLK-HO-WENO | FVM | accepted | The evaluated Burgers WENO boundary traces and Gauss–Lobatto interior samples have the stated quadrature mean. A single cellwise Zhang–Shu factor preserves that mean and puts all samples in the interval. |
| `CFDLean.Exec.FV.Contracts.Blocks.cartesianIntegrate_eq_sum` | BLK-HO-WENO | FVM | accepted | The evaluated Burgers WENO boundary traces and Gauss–Lobatto interior samples have the stated quadrature mean. A single cellwise Zhang–Shu factor preserves that mean and puts all samples in the interval. |
| `CFDLean.Exec.FV.Contracts.Blocks.eulerLine_strict_domain` | BLK-HO-EULER | FVM | accepted | On the two supported periodic mesh families the exact-real Euler result is conditional on strict admissibility of every actual conserved trace and interior sample, the conservative mean identity and the sample CFL at every actual stage. |
| `CFDLean.Exec.FV.Contracts.Blocks.eulerLine_modelContract` | BLK-HO-EULER | FVM | accepted | On the two supported periodic mesh families the exact-real Euler result is conditional on strict admissibility of every actual conserved trace and interior sample, the conservative mean identity and the sample CFL at every actual stage. |
| `CFDLean.Exec.FV.Contracts.Blocks.eulerLine_fluxContract` | BLK-HO-EULER | FVM | accepted | On the two supported periodic mesh families the exact-real Euler result is conditional on strict admissibility of every actual conserved trace and interior sample, the conservative mean identity and the sample CFL at every actual stage. |
| `CFDLean.Exec.FV.Contracts.Blocks.chain_reconstructionContract` | BLK-HO-MUSCL | FVM | accepted | Normalized line masses yield the reconstruction contract for the actual external sample slots. |
| `CFDLean.Exec.FV.Contracts.Blocks.chain_partitionContract` | BLK-HO-MUSCL | FVM | accepted | MUSCL and Lobatto chains have balanced signed full areas at every subcell. |
| `CFDLean.Exec.FV.Contracts.Blocks.periodicChain_partition` | BLK-HO-MUSCL | FVM | accepted | Each line occurrence has a matching auxiliary transfer in the periodic partition. |
| `CFDLean.Exec.FV.Contracts.Blocks.periodicChain_reconstruction` | BLK-HO-MUSCL | FVM | accepted | Actual periodic left and right traces and conservative sample means instantiate the reconstruction contract. |
| `CFDLean.Exec.FV.Contracts.Blocks.cartesianChain_partition` | BLK-HO-MUSCL | FVM | accepted | Each Cartesian line and quadrature index has its own balanced subcell chain. |
| `CFDLean.Exec.FV.Contracts.Blocks.cartesianChain_reconstruction` | BLK-HO-MUSCL | FVM | accepted | The weighted directional mean and actual Cartesian traces instantiate the reconstruction contract. |
| `CFDLean.Exec.FV.Contracts.Blocks.unlimited_muscl_trace_outside` | BLK-HO-MUSCL | FVM | accepted | An unlimited midpoint from actual uniform periodic means can exceed their interval. |
| `CFDLean.Exec.FV.Contracts.Blocks.rawLineTraces_eq_lift` | BLK-HO-MUSCL | FVM | accepted | The strict periodic provider evaluates the shared trace lift without fallback. |
| `CFDLean.Exec.FV.Contracts.Blocks.scalar_muscl_periodic_contract` | BLK-HO-MUSCL | FVM | accepted | Bounded scalar periodic midpoint traces meet the reconstruction and partition contracts. |
| `CFDLean.Exec.FV.Contracts.Blocks.scalar_muscl_cartesian_contract` | BLK-HO-MUSCL | FVM | accepted | The executed directional Cartesian limiter instantiates the interval reconstruction contract. |
| `CFDLean.Exec.FV.Contracts.Blocks.scalar_barth_jespersen_cartesian_contract` | BLK-HO-MUSCL | FVM | accepted | The executed Cartesian Barth–Jespersen path instantiates the interval reconstruction contract. |
| `CFDLean.Exec.FV.Contracts.Blocks.scalar_weno_periodic_contract` | BLK-HO-WENO | FVM | accepted | Conservative scaling of the actual periodic JS5 endpoints and midpoint supplies the interval guard. |
| `CFDLean.Exec.FV.Contracts.Blocks.cartesianWenoPoint_component_mean` | BLK-HO-WENO | FVM | accepted | The raw Cartesian WENO endpoints and transverse Lobatto nodes recover each conserved mean. |
| `CFDLean.Exec.FV.Contracts.Blocks.scalar_weno_cartesian_contract` | BLK-HO-WENO | FVM | accepted | One cellwise factor supplies the interval guard for the actual Cartesian WENO and Lobatto samples. |
| `CFDLean.Exec.FV.Contracts.Blocks.eulerLine_lobatto_mean` | BLK-HO-EULER | FVM | accepted | The Euler three-node reconstruction recovers all three conserved components. |
| `CFDLean.Exec.FV.Contracts.Blocks.eulerLine_reconstructedRun_mem` | BLK-HO-EULER | FVM | accepted | The area-generic split proves strict Euler membership on the real periodic tableau under the actual stage guards. |
| `CFDLean.Exec.FV.Contracts.Blocks.eulerCartesian_reconstructedRun_mem` | BLK-HO-EULER | FVM | accepted | The accepted area-generic two-dimensional split proves strict Euler membership on the concrete Cartesian tableau under its actual stage guards. |
| `CFDLean.Exec.FV.Contracts.Blocks.cartesian_linear_pair_mean` | BLK-HO-MUSCL | FVM | accepted | Opposite midpoints average to the mean for the selected Cartesian linear reconstruction. |
| `CFDLean.Exec.FV.Contracts.Blocks.scalar_cartesian_midpoint_contract` | BLK-HO-MUSCL | FVM | accepted | The actual four midpoint samples with directional means instantiate the Cartesian interval contract. |
| `CFDLean.Exec.FV.Contracts.Blocks.eulerLine_muscl_contract` | BLK-HO-EULER | FVM | accepted | The raw conserved periodic Euler MUSCL samples have the exact mean and satisfy the contract under strict membership. |
| `CFDLean.Exec.FV.Contracts.Blocks.eulerLine_weno_contract` | BLK-HO-EULER | FVM | accepted | Raw periodic Euler WENO endpoints and Lobatto samples satisfy the contract under strict membership. |
| `CFDLean.Exec.FV.Contracts.Blocks.eulerCartesian_muscl_contract` | BLK-HO-EULER | FVM | accepted | Both actual Cartesian Euler MUSCL reconstruction routes satisfy the sample contract under strict membership. |
| `CFDLean.Exec.FV.Contracts.Blocks.eulerCartesian_weno_contract` | BLK-HO-EULER | FVM | accepted | Actual Cartesian Euler WENO and transverse Lobatto samples meet the conservative reconstruction contract under strict membership. |
| `CFDLean.Exec.FV.CartesianWeno.lineMeans_component` | BLK-HO-WENO | FVM | accepted | A component of each reconstructed line mean is the shared transverse polynomial evaluated at that node. |
| `CFDLean.Exec.FV.Contracts.Blocks.reconstructedCFL_iff_normalized` | BLK-HO-DRIVER | FVM | accepted | The per-sample CFL equals the driver check with a rate normalized once by the weighted sample volume. |
| `CFDLean.Exec.FV.Contracts.Blocks.point_reconstructedStep_eq_driver` | BLK-HO-DRIVER | FVM | accepted | The one-point method uses the actual selected pair, shared scatter and inverse volume in the real driver update. |
| `CFDLean.Exec.FV.Contracts.Blocks.cartesian_reconstructedStep_eq_driver` | BLK-HO-DRIVER | FVM | accepted | The actual shared Cartesian quadrature and ordered scatter give the real reconstructed driver update. |
| `CFDLean.Exec.FV.Contracts.Blocks.eulerCartesianMusclTrace_eq_raw_lift` | BLK-HO-DRIVER | FVM | accepted | The real native conserved-state lift and formal Cartesian MUSCL provider select the same raw traces without fallback or a primitive map. |
| `CFDLean.Exec.FV.Contracts.Blocks.cartesian_midpoint_reconstructedStep_eq_driver` | BLK-HO-DRIVER | FVM | accepted | The actual Cartesian MUSCL point transfer and indexed scatter are the exact-real reconstructed operator. |
| `CFDLean.Exec.FV.Contracts.HighOrderBinary64.reference_uses_shared_tableau` | HO64-REF | FVM | accepted | The final slot of the shared tableau is the existing SSPRK3 Burgers step. |
| `CFDLean.Exec.FV.Contracts.HighOrderBinary64.muscl_stage_cover` | HO64-MUSCL | FVM | accepted | A collected outward van Leer MUSCL slot encloses the corresponding real SSPRK3 state. |
| `CFDLean.Exec.FV.Contracts.HighOrderBinary64.CheckedTrace.final_cover` | HO64-MUSCL | FVM | accepted | The final enclosure of a checked trace follows the real reference on its saved timestep words. |
| `CFDLean.Exec.FV.Contracts.HighOrderBinary64.muscl_record_sound` | HO64-RUN | FVM | accepted | A serialized MUSCL certificate comes from a checked trajectory covering all saved stages. |
| `CFDLean.Exec.FV.Contracts.HighOrderBinary64.weno_stage_cover` | HO64-WENO | FVM | accepted | A collected outward WENO-JS5 stage encloses the corresponding real SSPRK3 state. |
| `CFDLean.Exec.FV.Contracts.HighOrderBinary64.weno_record_sound` | HO64-WENO | FVM | accepted | A serialized WENO-JS5 certificate comes from a checked trajectory covering all saved stages. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.certifyBurgersPrefixes_sound` | MD64-B | FVM | accepted | The Cartesian Burgers checker bounds every accepted prefix and all recorded stages. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.intervalEulerLineForward_sound` | MD64-E1 | FVM | accepted | Euler line interval transfer and rate operations enclose the corresponding exact stage. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.certifyEulerLineStep_sound` | MD64-E1 | FVM | accepted | An accepted Euler line step bounds all six slots and enforces the audited thermodynamic margins. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.certifyEulerLinePrefixes_sound` | MD64-E1 | FVM | accepted | Euler line prefix certification composes the exact stages at the recorded binary64 times. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.intervalEulerCartesianForward_sound` | MD64-E2 | FVM | accepted | The Cartesian Euler interval stage encloses the same real update and rate on the indexed mesh. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.certifyEulerCartesianStep_sound` | MD64-E2 | FVM | accepted | An accepted Cartesian Euler step bounds all six slots and verifies thermodynamic margins. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.certifyEulerCartesianPrefixes_sound` | MD64-E2 | FVM | accepted | The Cartesian Euler checker preserves the enclosure at every accepted prefix. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.certifySlot_sound` | MD64-RUN | FVM | accepted | The certified stage bounds imply the width, volume-weighted error and component budgets. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.cflChecks_sound` | MD64-RUN | FVM | accepted | The stage rate check implies the exact local Courant cap. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.thermodynamicBranch_sound` | MD64-RUN | FVM | accepted | An accepted admissibility predicate determines the branch used for the corresponding exact state. |
| `CFDLean.Exec.FV.Contracts.Multidimensional.checkThermodynamicMargins_sound` | MD64-RUN | FVM | accepted | Accepted thermodynamic margins prove the exact density and pressure floors. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.burgersLineLegacyStageBounds_agree` | F6-B1-CHAIN | FVM | accepted | The F6 and HO64 MUSCL and WENO stage frames and legacy bound projections agree under the common gates at the historical working precisions. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.BurgersLineReplay.check_sound` | F6-B1-CHAIN | FVM | accepted | Relates all six accepted scalar line stages to the ordered real SSPRK3 profiles and bounds their discrepancies. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.certifyBurgersLineSegments_sound` | F6-B1-CHAIN | FVM | accepted | Composes scalar line inclusions and stage bounds from the original enclosed state. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.EulerLineReplay.check_sound` | F6-E1-CHAIN | FVM | accepted | Encloses the accepted real Euler line stages and checks their thermodynamic floors. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.certifyEulerLineSegments_sound` | F6-E1-CHAIN | FVM | accepted | Checks every saved Euler line stage against one exact real trajectory across segment boundaries. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.eulerLineSegmentMargins_sound` | F6-E1-CHAIN | FVM | accepted | Retains the density and pressure floors at each checked Euler line stage across all segments. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.flattenSegments_sound` | F6-RESUME | FVM | accepted | Certifies the decoded step sequence and telescopes inclusions over the ordered segments. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.classifyInterval_sound` | F6-STABILITY | FVM | accepted | Distinguishes proven acceptance and proven refusal for a two-sided interval bound. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.promoteDyadic_preservesFits` | F6-STABILITY | FVM | accepted | Outward re-expression at higher precision preserves the inherited enclosure. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.changeBoxBasis_sound` | F6-STABILITY | FVM | accepted | A checked rational inverse transports the old enclosure through the basis and its inverse. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.shadowSlots_l1_le` | F6-STABILITY | FVM | accepted | First-order periodic Burgers under the shared-box CFL contracts the discrepancy at every real SSPRK3 stage. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.certifyBurgersCartesianSegments_sound` | F6-CAMPAIGN | FVM | accepted | Composes the Cartesian Burgers stage-certificate relations and exact elapsed time across segments. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.certifyEulerCartesianSegments_sound` | F6-CAMPAIGN | FVM | accepted | Composes Cartesian Euler stage certificates for the exact-discrete reference. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.eulerCartesianSegmentMargins_sound` | F6-CAMPAIGN | FVM | accepted | Retains the thermodynamic floors at each checked Euler Cartesian stage across segment boundaries. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.nativeResume_append` | F6-RESUME | FVM | accepted | Splitting the fixed scheduled evolution preserves the order of effects and the resulting cursor. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.burgersLineShadowSegments_sound` | F6-STABILITY | FVM | accepted | Each accepted shadow report has six checked stage bounds on the exact trajectory from decoded genesis. |
| `CFDLean.Exec.E1.Interval.logInterval_sound` | F7-PHI | FVM | candidate | The dyadic logarithm encloses the ideal real logarithm. |
| `CFDLean.Exec.FV.Contracts.EulerFace.checkNativeFace_sound` | F7-PHI | FVM | candidate | An accepted binary64 face check proves the real condition and the reported enclosures. |
| `CFDLean.Exec.FV.Contracts.EulerFace.endpoints_agree` | F7-ENDPOINTS | FVM | candidate | Native endpoint coefficient functions use the historical word computation. |
| `CFDLean.Exec.FV.Contracts.EulerFace.selectWaveBound_sound` | F7-CONE | FVM | candidate | Native selection binds the outward coefficient and bounds the physical-root wave radius. |
| `CFDLean.Exec.FV.Contracts.EulerFace.selectGreedy_sound` | F7-GREEDY | FVM | candidate | A selected greedy coefficient retains a direct decoded-face certificate. |
| `CFDLean.Exec.FV.Contracts.EulerFace.verifyRun_sound` | F7-STAGES | FVM | candidate | Successful one-step replay supplies verified reference face conditions and the exact normalized CFL bound. |
| `CFDLean.Exec.FV.Contracts.EulerFace.endpointTransfer_agree` | F7-ENDPOINTS | FVM | candidate | The fixed speed used by the checked endpoint policy realizes the historical Rusanov transfer in both drivers. |
| `CFDLean.Exec.FV.Contracts.EulerFace.replayGreedy_prefixChecked` | F7-GREEDY | FVM | candidate | The checked selected coefficient proves feasibility of earlier accepted reciprocals. |
| `CFDLean.Exec.FV.Contracts.EulerFace.positiveDefect_slowerRate_refused` | F7-GREEDY | FVM | candidate | A rigorously positive defect refutes slower candidate speeds by convex feasibility of the reciprocal prefix. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.uncontaminatedWindow_sound` | F8-WINDOW | FVM | candidate | An initial dependency cone with equal data gives equal window states for local FE updates. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.measurementTime_sound` | F8-WINDOW | FVM | candidate | The exact unit-speed shock remains between the selected endpoints throughout the accepted time interval. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.replayBoundaryStep_sound` | F8-EXEC | FVM | candidate | Each reference stage records the output of the shared transfer update. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.boundedLine_FE_local` | F8-WINDOW | FVM | candidate | The ordered first-order line update at an interior cell uses only its three neighboring inputs. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.boundedLine_window` | F8-WINDOW | FVM | candidate | Two bounded-line FE evolutions with matching ancestor inputs agree on the measured window. |
| `CFDLean.Exec.FV.Contracts.EulerBoundary.referenceAdvance_cast` | F8-COMPONENTS | FVM | candidate | The actual rational transfer update casts to the real forward Euler operator. |
| `CFDLean.Exec.FV.Contracts.EulerHO.first_order_face_trace_eq_mean` | F9-INDEXED-FIRST-TRACE | FVM | candidate | Both chart directions select the exact owning cell mean from the planar first-order sample group. |
| `CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBudgetInput.evaluate_sound` | F9-BLEND-RECON-BUDGET | FVM | candidate | The outward decoded reconstruction calculation encloses the exact-real allowance under the normalized weights. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionUnbudgeted_sound` | F9-BLEND-RECON-FE | FVM | candidate | Outward arithmetic encloses the decoded entropy change plus the signed incident entropy transfer. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionDirectCharge_sound` | F9-BLEND-RECON-FE | FVM | candidate | The direct boundary charge enclosure uses the actual conserved transfer and the owner entropy variables. |
| `CFDLean.Exec.FV.Contracts.EulerHO.interpolateEntropyFlux_sound` | F9-BLEND-RECON-FE | FVM | candidate | One factor interpolates the two outward entropy transfer enclosures with the exact real weights. |
| `CFDLean.Exec.FV.Contracts.EulerHO.signedReconstructionFold_sound` | F9-BLEND-RECON-FE | FVM | candidate | The signed incident fold encloses the same oriented real face sum. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionResolvedBound_sound` | F9-BLEND-RECON-FE | FVM | candidate | A resolved nonpositive upper endpoint implies the signed cell inequality. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionResidualSearch_sound` | F9-BLEND-RECON-FE | FVM | candidate | Acceptance at any rung of the precision ladder gives the same real cell bound. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionSameRecord_sound` | F9-BLEND-RECON-FE | FVM | candidate | Unchanged means with constant samples and zero net entropy charges give zero residual and allowance. |
| `CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionEntropyNode.evaluate_sound` | F9-BLEND-RECON-FE | FVM | candidate | A prepared node encloses its real paired entropy or direct-charge contribution. |
| `CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionEntropyNode.zeroEntropy_sound` | F9-BLEND-RECON-FE | FVM | candidate | A verified zero node contributes exactly zero real entropy transfer. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionPairedFlux_sound` | F9-BLEND-RECON-FE | FVM | candidate | The prepared face enclosure agrees with its weighted node charges or whole direct charge. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionPairedValue_zero` | F9-BLEND-RECON-FE | FVM | candidate | The exact zero node predicates give a zero face value under the direct-charge condition. |
| `CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionEntropyFace.entropy_sound` | F9-BLEND-RECON-FE | FVM | candidate | The selected entropy flux encloses the real endpoint interpolation or direct charge on the applied transfer. |
| `CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionEntropyFace.zeroAt_sound` | F9-BLEND-RECON-FE | FVM | candidate | A zero face classification gives an exact zero entropy value under the endpoint directness condition. |
| `CFDLean.Exec.FV.Contracts.EulerHO.checkReconstructionBlendCell_sound` | F9-BLEND-RECON-FE | FVM | candidate | An accepted decoded cell comparison gives its signed real inequality under the prepared flux and exact-zero hypotheses. |
| `CFDLean.Exec.FV.Contracts.EulerHO.evaluateCombinationEntropy_sound` | F9-BLEND-RECON-SSP | FVM | candidate | The ledger encloses the output entropy minus the weighted input entropies of the recorded decoded states. |
| `CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBudgetInput.validate_sound` | F9-BLEND-RECON-BUDGET | FVM | candidate | A validated reconstruction has positive normalized weights and admissible decoded means and nodes. |
| `CFDLean.Exec.FV.Contracts.EulerHO.WeakBudgetData.exactMeanEquality_sound` | F9-BLEND-RECON-FE | FVM | candidate | A checked uniform weak endpoint gives equality of the observed entropy and the existing weak target. |
| `CFDLean.Exec.FV.Contracts.EulerHO.weakMeanResidualWithEquality_sound` | F9-BLEND-RECON-FE | FVM | candidate | The weak comparator encloses its residual on the certified equality and the ordinary interval path. |
| `CFDLean.Exec.FV.Contracts.EulerHO.checkReconstructionBlendCell_admissible` | F9-BLEND-RECON-FE | FVM | candidate | An accepted cell comparison validates the actual decoded output state. |
| `CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionTrialData.checkCell_sound` | F9-BLEND-RECON-FE | FVM | candidate | The executed trial comparator bounds the signed cell residual and validates the decoded output under its checked input and anchor premises. |
| `CFDLean.Exec.FV.Contracts.EulerHO.sumWeighted_sound` | F9-BLEND-RECON-SSP | FVM | candidate | The native tableau accumulation encloses the weighted sum of its cell defects in the recorded order. |
| `CFDLean.Exec.FV.Contracts.EulerHO.checkWeakSeedEvidence_sound` | F9-BLEND-RECON-FE | FVM | candidate | The successful weak endpoint batch encloses the admitted decoded residual in each cell and binds its exact witness. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionFEWeights_exact` | F9-BLEND-RECON-SSP | FVM | candidate | The computed FE contribution weights match the exact Shu–Osher coefficients. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionCombinationWeights_exact` | F9-BLEND-RECON-SSP | FVM | candidate | The computed combination-defect weights match the actual Shu–Osher propagation. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionPatchAddition_sound` | F9-BLEND-RECON-SSP | FVM | candidate | A weighted patch update encloses the real signed increment used by the executed ledger. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionStepUpper_sound` | F9-BLEND-RECON-SSP | FVM | candidate | The ledger upper endpoint bounds the signed entropy change under the checked FE and combination hypotheses. |
| `CFDLean.Exec.FV.Contracts.EulerHO.verify_euler_ho_sound` | F9-REPLAY | FVM | candidate | A successful replay identifies the exact regenerated canonical report. |
| `CFDLean.Exec.FV.Contracts.EulerHO.collectExpandedStep_sound` | F9-REPLAY | FVM | candidate | The verified batch accumulator appends the unchanged full step before compact projection. |
| `CFDLean.Exec.FV.Contracts.EulerHO.reconstructionStepUpperJson_sound` | F9-BLEND-RECON-SSP | FVM | candidate | The completed step JSON binds its entropy upper endpoint to the two checked accumulators. |
| `CFDLean.Exec.FV.Contracts.EulerHO.weakMeanResidualJson_binding` | F9-BLEND-RECON-NATIVE | FVM | candidate | The native low seed field serializes the box, precision and branch of the accepted weak comparison. |
| `CFDLean.Exec.FV.Contracts.EulerHO.radial_preserves_mean` | F9-RADIAL | FVM | candidate | A common radial factor preserves the reconstructed mean. |
| `CFDLean.Exec.FV.Contracts.EulerHO.radial_feasible_prefix` | F9-RADIAL | FVM | candidate | Every tested radial contraction inside the feasible prefix satisfies the radial hypotheses. |
| `CFDLean.Exec.FV.Contracts.EulerHO.subcell_entropy_budget` | F9-RADIAL | FVM | candidate | The subcell composition gives its signed entropy budget under the checked conditions. |
| `CFDLean.Exec.FV.Contracts.EulerHO.weakBudgetAt_sound` | F9-RADIAL | FVM | candidate | The computed weak budget encloses the sample and oriented face contributions. |
| `CFDLean.Exec.FV.Contracts.EulerHO.weakBudgetCeilings_sound` | F9-RADIAL | FVM | candidate | The cached per-cell enclosures contain the same real weak budget. |
| `CFDLean.Exec.FV.Contracts.EulerHO.checkedWeakMean_sound` | F9-RADIAL | FVM | candidate | The checked weak residual bounds the entropy of the decoded updated mean. |
| `CFDLean.Exec.FV.Contracts.EulerHO.checkedWeakCache_sound` | F9-RADIAL | FVM | candidate | A checked weak step carries the same budget enclosure and its exact equality witness. |
| `CFDLean.Exec.FV.Contracts.EulerHO.combineInheritedEntropy_sound` | F9-RADIAL | FVM | candidate | The paired enclosure and exact identity describe the rational SSP combination budget. |
| `CFDLean.Exec.FV.Contracts.EulerHO.radialIdentity_sound` | F9-RADIAL | FVM | candidate | A valid inherited identity and matching normalized trial samples give an exactly zero radial residual. |
