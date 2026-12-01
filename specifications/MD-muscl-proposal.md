# Periodic fixed-mesh scalar MUSCL with a cellwise limiter

**Decision requested.** Independently freeze MD-MUSCL-F/B/Z/K/C/R/A before Lean implementation.
Exact parent `f929dfb0e102c0e6cf801017f1c7918e8a45ade9`. Use the [accepted periodic mesh](../reviews/MD-MESH/Acceptance.md),
[incident-offset reconstruction](../reviews/LR/Amendment-1_Acceptance.md),
[fixed-mesh scalar advection](../reviews/SA/Acceptance.md), and [conservative assembly](../reviews/MD/Acceptance.md).

The [draft result map](MD-muscl-results.json) reserves the claim IDs for this review.

## Stencil and trace definitions

Let `N ≥ 2`, `s ∈ ℝ`, and `q = 1/N`. Use the accepted mesh geometry `G` with
`Cell N = Fin N × Fin N` in row-column order, the east and north oriented face blocks,
positive volumes `q²`, and empty boundary index `Fin 0`. The given scalar field is
`u : Cell N → ℝ`. Compute the raw gradient `g k` using LR-A1 `gradientAt` with its
east and north sample labels, supplied displacements `d = (q,0)`, `e = (s q,q)`,
and the nonzero determinant from MD-MESH-LR.

For each cell `k`, use these four incidences. In the table `n₀ = neighbor 0` and
`n₁ = neighbor 1` are the accepted permutations. The notation `oₜ(f),oₕ(f)`
denotes the two offsets from LR-A1 `faceOffsets`.

| Direction at cell `k` | Neighbor label | Incident face | Offset at `k` | Displacement toward neighbor in the cell's lift |
| --- | --- | --- | --- | --- |
| East | `n₀ k` | `(0,k)` | `oₜ(0,k)` | `d` |
| West | `n₀.symm k` | `(0,n₀.symm k)` | `oₕ(0,n₀.symm k)` | `−d` |
| North | `n₁ k` | `(1,k)` | `oₜ(1,k)` | `e` |
| South | `n₁.symm k` | `(1,n₁.symm k)` | `oₕ(1,n₁.symm k)` | `−e` |

Take `m_k` and `M_k` to be the minimum and maximum over the center value and the four
listed neighbor values. Both incidences still count when neighboring labels coincide, as they
can at `N = 2`. Repeated values have the same minimum and maximum, while the two physical
offsets in a direction pair remain distinct.

For an incident offset `o`, set `δ = dot (g k) o`. Define the candidate factor

```text
r_k(δ) = min(1, (M_k − u_k) / δ)   if δ > 0
       = min(1, (m_k − u_k) / δ)   if δ < 0
       = 1                        if δ = 0.
φ_k    = min over the four incident offsets of r_k(δ).
```

The same `φ_k` scales the gradient for all four incidences of `k`.
At oriented face `f`, use LR-A1 `interiorTracesAt` with `G.interfaces`, `u`,
the field `k ↦ φ_k • g k`, and `faceOffsets s f`. This yields ordered values
`(u_L(f),u_R(f))`. The trace adapter also admits a supplied factor field `λ` in place of `φ`
for the zero-factor specialization. The limited method uses the computed `φ`.

## Residual and update

For fixed transport velocity `a : Vector 2`, let `S_f = G.interiorArea f` and
`σ_f = dotProduct a S_f`. Use the existing `ScalarAdvection.flux` on the ordered traces.
Its value is `max(σ_f,0) u_L(f) + min(σ_f,0) u_R(f)`, including zero rate at `σ_f = 0`.
Pass the resulting oriented transfers to `FixedMesh.residual` with the empty boundary map,
then apply `FixedMesh.step G.volume dt u` to the resulting residual. All claims use the
same timestep for all cells.

## Affine hypothesis and obligations

For a cell, let `D_E,D_W,D_N,D_S` be the four lifted neighbor displacements listed above.
The geometric hypothesis is that every offset used in `φ_k` lies in the convex hull of
`{0,D_E,D_W,D_N,D_S}`. Explicitly, for each offset `o` there are five nonnegative
weights summing to one with `o = w₀ • 0 + w_E • D_E + w_W • D_W + w_N • D_N + w_S • D_S`.
On the accepted Cartesian and sheared meshes each of the four offsets equals half the
corresponding lifted neighbor displacement. The weights `1/2` at zero and `1/2` at the
corresponding displacement therefore witness the hypothesis. The identity includes both
periodic seams in the appropriate cell lifts.

A **nonwrapping cardinal stencil** at `k = (j,i)` means `1 ≤ i,j ≤ N−2` using
the natural index values. For the affine result use `u(k) = A + dot β (centroid s k)`
and the same formula at the four neighbors of each cell under consideration. At that cell
the four sample differences are `dot β D_E`, `dot β D_W`, `dot β D_N`, `dot β D_S`.
The accepted LR-A1 affine result recovers `g k = β`. At a face where both incident
cardinal stencils are nonwrapping, the face is LR-A1 chart-local. Canonical affine data
across a seam are outside the affine claim.

| ID | Exact-real claim |
| --- | --- |
| MD-MUSCL-F | For every field and cell, the computed factor satisfies `0 ≤ φ_k ≤ 1`. The center value is in the stencil interval, so each nonzero-deviation ratio is nonnegative. |
| MD-MUSCL-B | For every field and every incident offset of `k`, `m_k ≤ evaluateAt u_k (φ_k • g k) o ≤ M_k`. In particular both face slots satisfy their respective incident cell bounds. The negative-deviation inequality uses the upper bound on its ratio with the sign of `δ` reversed on multiplication. |
| MD-MUSCL-Z | Supplying the factor field `λ ≡ 0` gives the LR-A1-Z ordered piecewise-constant traces. The fluxes, assembled residual and step equal the accepted first-order scalar-advection fluxes, residual and `geometryStep` on the same geometry, for every velocity and timestep. |
| MD-MUSCL-K | For a constant field `u ≡ K`, the raw gradients vanish, `φ_k = 1` at every cell, the ordered traces are `(K,K)`, and the residual vanishes by accepted mesh closure and SA consistency. The update leaves every cell equal to `K`. |
| MD-MUSCL-C | For every field, velocity and timestep, the global residual sum is zero and `Σ_k G.volume k * step(u)_k = Σ_k G.volume k * u_k`. The proof is the accepted closed fixed-mesh assembly and step balance for the constructed single transfer per face. |
| MD-MUSCL-R | For independent cell and oriented-face bijections, reindex geometry through `Geometry.reindex`. Transport the field, displacement rows and ordered per-face offsets by inverse lookup, and carry each stencil sample label, incident face label and opposite cell label forward through its equivalence. The same four deviations and local values give the same factor at the relabeled cell. The ordered traces and flux agree at the relabeled face, and the residual and updated mean agree at the relabeled cell. |
| MD-MUSCL-A | Under the stated hull hypothesis and canonical affine data on a nonwrapping cardinal stencil, `φ_k = 1`. The unscaled deviation is a convex combination of the five stencil differences, so it already lies in `[m_k−u_k,M_k−u_k]`. Prove the hull hypothesis on both mesh variants as above. At a face with both cardinal stencils nonwrapping, both limited traces equal `A + dot β (facePoint s f)`. |

## Exact controls and exclusions

The [rational oracle](../benchmarks/ReviewCases/md_muscl_oracle.py) derives offsets and area vectors from
polygon edges, uses elimination for the raw gradients and computes factors by intersecting closed
admissible ray intervals. It checks an active factor `2/5`, inactive factors `1`, and the fully limited
factors `0` on the sheared `N = 2, s = 1/2` fixture with field `(1,3,2,7)`.
The east and north seam faces of cell 3 both have limited traces `(7,1)`. For velocity `(1,−1)`
their fluxes are `21/4` and `−1/2`. With `dt = 1/8` the updated means are
`(67/40,33/8,16/5,4)`, and the integral stays `13/4`. Forced zero factors yield the first-order
means `(2,13/4,29/8,33/8)`. The oracle reverses both seam transfers, independently relabels
cells and faces, and tests constants and affine data on Cartesian and sheared `N = 4` charts.
The implementation will replay these controls through production definitions.

This scope is exact-real scalar reconstruction with one Forward Euler step. The local bound is a
trace property. No maximum principle for updated means, CFL or order-of-accuracy claim is proposed.
Execution and SSP refinement belong to MD-MUSCL-X. Systems, Burgers in 2D, higher reconstructions,
boundary policies and machine-arithmetic certification remain out of scope.
