# Proposed LR amendment 1 for periodic seams

**Decision requested.** Independently freeze this scoped amendment before Lean implementation.
Review base `6d5c5e33c864c6da61fc890992033cddfd919ddc`.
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

## Factored reconstruction API

Use `Vector 2 = Fin 2 → ℝ`, the existing dot product and the accepted
`Assembly.Interfaces C I B` for incidence. The following signatures specify the mathematical API.
Here `u : C → ℝ` is the cell field and `g : C → Vector 2` is a supplied gradient field.

```lean
det (d e : Vector 2) : ℝ
gradientOf (d e : Vector 2) (δd δe : ℝ) (h : det d e ≠ 0) : Vector 2
evaluateAt (u : ℝ) (g o : Vector 2) : ℝ
interiorTracesAt (m : Assembly.Interfaces C I B) (u : C → ℝ) (g : C → Vector 2)
    (f : I) (offsets : Vector 2 × Vector 2) : ℝ × ℝ
boundaryTraceAt (m : Assembly.Interfaces C I B) (u : C → ℝ) (g : C → Vector 2)
    (b : B) (offset : Vector 2) : ℝ
```

Write `D = det d e = dₓ eᵧ − dᵧ eₓ`.
The two coordinates of `gradientOf d e δd δe h` are
`((eᵧ δd − dᵧ δe)/D, (dₓ δe − eₓ δd)/D)`. Require `D ≠ 0`, allowing either sign.
`evaluateAt u g o = u + dot g o`. For `i = m.tail f` and `j = m.head f`,
`interiorTracesAt m u g f (oₜ,oₕ) = (evaluateAt (u i) (g i) oₜ, evaluateAt (u j) (g j) oₕ)`.
`boundaryTraceAt m u g b o = evaluateAt (u (m.owner b)) (g (m.owner b)) o`.

The original API specializes these definitions by ordinary chart differences. The implementation must
establish these equalities, using the original validity certificate for the chart determinant in the first row.

| Existing API | Equal factored expression |
| --- | --- |
| `gradient x u i (j,k) h` | `gradientOf (x j − x i) (x k − x i) (u j − u i) (u k − u i) h'`, where `h'` is `h` read as the nonzero determinant of those displacements. |
| `evaluate x u g i p` | `evaluateAt (u i) (g i) (p − x i)`. |
| `interiorTraces p m u g f` | `interiorTracesAt m u g f (p.interior f − p.centroid (m.tail f), p.interior f − p.centroid (m.head f))`. |
| `boundaryTrace p m u g b` | `boundaryTraceAt m u g b (p.boundary b − p.centroid (m.owner b))`. |

Every existing LR declaration retains its signature. The accepted LR result bindings,
pretty and raw theorem types, and exact controls are preserved. Factoring can change definition bodies
to delegate to the new API.

## Periodic stencil and offsets

For every `N ≥ 2` and shear `s ∈ ℝ`, let `q = 1/N`. Reuse the accepted
`Cell N = Fin N × Fin N`, `Face N = Fin 2 × Cell N`, `neighbor`, `cellIndex`,
`faceIndex`, `centroid` and `facePoint`. At cell `k = (j,i)` in row-column order,
`cellIndex N k = i + N·j`. Face `f = (a,k)` has direction `a = 0` for east and
`a = 1` for north, with `faceIndex N f = cellIndex N k + N²·a`.
Its tail is `k` and its head is `neighbor a k`.

| Function | Value |
| --- | --- |
| `sampleLabels N k` | `(neighbor 0 k, neighbor 1 k)`, in east then north order. |
| `displacements N s k` | `(d,e)` with `d = (q,0)` and `e = (s·q,q)`. |
| `seamPeriod N s (0,(j,i))` | `(1,0)` if `i = N−1`, otherwise `(0,0)`. |
| `seamPeriod N s (1,(j,i))` | `(s,1)` if `j = N−1`, otherwise `(0,0)`. |
| `liftedHead N s f` | `centroid s (neighbor a k) + seamPeriod N s f`. |
| `faceOffsets N s f` | `(v/2,−v/2)`, where `v = d` for east and `v = e` for north. |

All index inequalities and seam tests use the natural values of the `Fin N` indices.
A stencil at `k = (j,i)` is **nonwrapping** iff `i ≤ N−2` and `j ≤ N−2`.
A face is **chart-local** iff its tail is off the seam in its direction
(`i ≤ N−2` for east, `j ≤ N−2` for north) and both incident stencils are nonwrapping.
This definition also applies at shear zero. In the affine claims, use canonical centroid samples
`u k = A + dot β (centroid s k)` for arbitrary `A : ℝ` and `β : Vector 2`.
Affine reproduction across a seam is outside LR-A1-A. Such an extension would require explicitly
compatible affine samples for the lifted displacement equations and the two incident evaluations.

## Indexed stencil readings

Add a separate generator `generateSeam {α : Type} [Scalar α] {N : ℕ}
(h : 2 ≤ N) (embed : ℕ → α) (s : α)`. Preserve the accepted `Generated`, `generate`
and MD-MESH-X declarations and types. The new result exposes these indexed readings.

| Reading | Index and value type |
| --- | --- |
| `samples` | Each `Fin (N*N)` cell slot stores two `Fin (N*N)` indices, east then north. |
| `displacements` | Each `Fin (N*N)` cell slot stores two `Area α` vectors, east then north. |
| `offsets` | Each `Fin (2*(N*N))` face slot stores two `Area α` vectors, tail then head. |

Use the accepted mesh indices and incidence. With `qα = embed 1 / embed N`, the displacement
readings are `((qα,0),(s*qα,qα))`. The face readings are the selected displacement scaled by
`Scalar.half` and its negation. The existing `Scalar` operations suffice. No centroid subtraction
or period detection is needed in the indexed generator to obtain these readings.

Over `ℝ`, take `embed := fun n => (n : ℝ)` and let `a` be the result. Apply the existing
`Mesh2D.areaVector` to each vector entry individually. The equalities to prove are:

```text
a.samples[cellIndex N k] =
  (cellIndex N (sampleLabels N k).1, cellIndex N (sampleLabels N k).2)
mapBoth areaVector a.displacements[cellIndex N k] = displacements N s k
mapBoth areaVector a.offsets[faceIndex N f] = faceOffsets N s f
```

Here `mapBoth F (v,w) = (F v,F w)` is notation for the equalities, with no new API requirement.

## Obligations to freeze

| ID | Exact-real claim |
| --- | --- |
| LR-A1-K | For any `d,e` with `det d e ≠ 0`, `gradientOf d e 0 0 h = 0`. For a constant field `u ≡ K`, both sampled differences at each valid incident stencil vanish. With the gradients recovered there, every interior trace pair is `(K,K)` and each outward owner trace is `K`, for arbitrary supplied offsets. |
| LR-A1-A | For every periodic nonwrapping stencil at `k`, its supplied east and north displacements equal the canonical centroid differences to its sample labels. With the canonical affine field above, each such stencil recovers `β`. At a chart-local face `f`, the periodic offsets are the ordinary differences from each incident centroid to `facePoint s f`, and both traces computed from those recovered gradients equal `A + dot β (facePoint s f)`. |
| LR-A1-O | The first slot evaluates the tail with `oₜ`, the second evaluates the head with `oₕ`, and a boundary trace evaluates its owner with the supplied boundary offset. Reverse an interior face by swapping its endpoints and negating its area vector, leaving `u` and `g` in place. Transport the offsets as `(oₕ,oₜ)`. The new ordered trace pair is the old pair swapped. Neither cell's physical offset is negated. |
| LR-A1-R | For independent bijections `c : C ≃ C'`, `e : I ≃ I'` and `b : B ≃ B'`, transport incidence with `Geometry.reindex c e b`. Move the field and the two ordered displacement rows by inverse cell lookup, and each sample label forward by `c`. Both sampled differences, the determinant and its validity, and the recovered gradient at `c i` equal those at `i`. Move the interior offset pair by inverse face lookup with slots preserved and the boundary offset by inverse boundary lookup. The ordered trace at `e f` and outward owner trace at `b j` equal the old traces at `f` and `j`, respectively. |
| LR-A1-Z | For every field value `u` and offset `o`, `evaluateAt u 0 o = u`. Zero supplied gradients at both endpoints give `(u (m.tail f), u (m.head f))` for every offset pair. A zero supplied boundary owner gradient gives `u (m.owner b)`. No stencil assumption is required. |
| MD-MESH-LR | For `N ≥ 2`, every face satisfies `liftedHead N s f − centroid s k = v`, including both seams. Every cell has `det d e = q² > 0`. For every face, `centroid s k + v/2 = facePoint s f = liftedHead N s f − v/2`. The indexed generator agrees entrywise with the two sample labels, displacement vectors and incident offsets over `ℝ` by all three equalities above. |

Bind LR-A1-K/A/O/R/Z in the amendment result map. The `MD-MESH-LR` row in that map identifies
the scope for this review. Its Lean declarations will be bound only in the
[MD-MESH result map](MD-periodic-mesh-results.json). When implementation lands, the MD-MESH verifier
branch will require those declarations and remove the deferred status for that row. The accepted G/I/X
bindings remain as they are. At freeze, pin the amendment and the two seam-control oracle sources in
`scripts/verify.py` against the reviewed revision.

## Exact controls and exclusions

The [periodic mesh oracle](../benchmarks/ReviewCases/periodic_mesh_oracle.py) checks translated edges,
both slot offsets, determinant and seam counterexamples. The
[amendment oracle](../benchmarks/ReviewCases/lr_periodic_seam_oracle.py) adds exact scalar trace controls.
The [original LR oracle](../benchmarks/ReviewCases/fixed_mesh_linear_oracle.py) still checks the chart API.
Replay the seam tests through production definitions after the freeze. Boundary policies, limiting,
Euler reconstruction, solver stepping and machine-arithmetic claims are outside this amendment.
