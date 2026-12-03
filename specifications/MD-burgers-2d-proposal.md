# MD-BURGERS-2D proposal for periodic Burgers

**Decision requested.** Independently freeze MD-BURGERS-2D-C/K/R/Z/E/S and the driver requirements at the reviewed
proposal revision. Base `e15de8b9f8281032fd24206ff04305270f847b8e`. Reuse the accepted
[MD-MESH family](../reviews/MD-MESH/Acceptance.md), [LR-A1 seam reconstruction](../reviews/LR/Amendment-1_Acceptance.md),
[MD-MUSCL](../reviews/MD-MUSCL/Acceptance.md), and [MD-MUSCL-X kernel](../reviews/MD-MUSCL-X/Acceptance.md)
and [driver](../reviews/MD-MUSCL-X/Driver_Acceptance.md).

## Exact-real spatial operator

Let `N ≥ 2`, `s ∈ ℝ`, and `q = 1/N`. Use the MD-MESH geometry with volume `q²`, row-major cell IDs,
oriented east and north face blocks, and empty boundary index `Fin 0`. Cartesian geometry uses `s = 0`.
Use the area's stored orientation from owner to neighbor. The physical Burgers flux is
`f(u) = (u²/2)(1,1)`. For area vector `S_f` and ordered states `l,r`, define the integrated transfer by

```text
σ_f = S_f · (1,1)
α_f(l,r) = |σ_f| max(|l|, |r|)
F_f(l,r) = σ_f (l²/2 + r²/2)/2 − α_f(l,r) (r − l)/2.
```

The projection is signed in the central term. The dissipation uses its absolute value, with no square root
or additional face measure. At `s = 1` the east transfer vanishes, and at `s > 1` its central term changes
sign relative to Cartesian. The flux uses the existing scalar Burgers physical flux. Its identities are
`F_S(K,K) = (S · (1,1)) K²/2` and `F_{−S}(r,l) = −F_S(l,r)`.

Use the accepted MD-MUSCL-X three modes. First order reads the two incident means. MUSCL with `none` uses
LR-A1 raw gradients and factor one. MUSCL with `bj` uses the accepted cellwise Barth–Jespersen factors
from the cell and its four incidences, retaining the two distinct seam slots at `N = 2`. To state the
zero-factor reduction, also define the exact-real update with an explicit factor field `φ` using the
same LR-A1 trace evaluation with scaled gradient `φₖ gₖ`. The two sides use their own incident offsets
in the accepted lift. A single transfer from the ordered pair is added at the owner and subtracted at
the neighbor through the existing fixed-mesh scatter. For residual `R`, use the existing
`FixedMesh.step` convention `E(dt)u(k) = u(k) − (dt / Vₖ) R(u)(k)`.

## Exact-real stepping and proof obligations

With one common `dt`, use Forward Euler `E` and the existing [Shu–Osher maps](../CFDLean/Time/SSP.lean).
Their stage inputs are `u`, `u₁ = E(u)`, and, for the third Forward Euler call in SSPRK3,
`w = 3u/4 + E(u₁)/4`. SSPRK2 returns `(u + E(u₁))/2` and SSPRK3 returns `u/3 + 2E(w)/3`.
Every Forward Euler call reads its own input, including reconstruction and local dissipation. Use
`Scalar α` and the comparisons already required by reconstruction. Reuse the accepted indexed
reconstruction, scatter, advance, and SSP composition with the Burgers flux substituted at the point
of transfer. Retain the scalar advection entry points. Interpret the indexed kernel over `ℝ` with natural
number embedding by cast.

The following claims quantify over every generated grid, arbitrary real input means and any common
real timestep. The [proposed result map](MD-burgers-2d-results.json) reserves the result IDs.

| ID | Claim and proof route |
| --- | --- |
| MD-BURGERS-2D-C | For each mode the residual sums to zero and the Forward Euler update preserves `Σₖ Vₖ uₖ` by fixed-mesh balance with empty boundary data. SSPRK2 and SSPRK3 preserve the same linear functional by the existing SSP lemmas. |
| MD-BURGERS-2D-K | For any real constant `K`, both traces are `K` in every mode. Consistency and MD-MESH cell closure give zero residual, so Forward Euler, SSPRK2 and SSPRK3 fix the constant. |
| MD-BURGERS-2D-R | Under independent cell and oriented-face bijections, transport the geometry and means, carry stencil and incidence labels forward, and read areas, displacements and slot offsets by inverse lookup. Ordered traces and transfers commute with face relabeling, and residuals and complete FE and SSP updates commute with cell relabeling. Use the accepted reconstruction relabeling argument, pointwise flux evaluation, fixed-mesh reindexing, and the same affine blends. |
| MD-BURGERS-2D-Z | With all supplied factors zero, the two ordered traces equal the incident means. Transfers, residuals, and Forward Euler updates equal first order. With the zero field supplied at every stage, the SSP maps also equal first order. |
| MD-BURGERS-2D-E | For `read U k = U[cellIndex N k]`, indexed ordered traces and transfers coincide with their exact-real counterparts read at `faceIndex`. Indexed residuals and Forward Euler updates coincide at `cellIndex`. Reuse MD-MESH and MD-MUSCL-X correspondence and fixed-mesh scatter refinement. |
| MD-BURGERS-2D-S | Reading the array SSPRK2 and SSPRK3 outputs at `cellIndex` gives the corresponding `Time.SSP` maps with the same exact-real Forward Euler operator and timestep. Reuse the reading and blend argument with the Burgers Forward Euler correspondence. |

## Exact rational controls

Run `python3 benchmarks/ReviewCases/md_burgers_2d_oracle.py`. The
[oracle](../benchmarks/ReviewCases/md_burgers_2d_oracle.py) reuses the reviewed polygon geometry,
independent gradient recovery and ray-interval limiter. Its signed seam case uses `l = 4`, `r = −2`.
On the `N = 2` east seam the respective transfers at `s = 1/2, 1, 3/2` are `17/4, 0, 7/4`; the
north seam transfer is `17/2`. It also reverses the east orientation. For row-major means
`(−2,0,−1,4)` and `dt = 1/32` it pins Forward Euler vectors and SSPRK2 and SSPRK3 cell entries for
all three modes at `s = 1/2`. For example, limited Forward Euler yields
`(−139/80, 7/8, −77/160, 75/32)` and the amount is `1/4`. Exact checks cover constant preservation,
amount at every stage, relabeling on both mesh families, forced zero factors, and detecting reuse of
the initial limiting factors. At implementation, replay the controls through the production
definitions, including the indexed `ℚ` specialization for the stage results.

## Native driver and empirical studies

Expose `fv2d --model burgers --mesh cartesian|sheared --n N` with the existing periodic options and
validation. Sheared requires explicit finite `--shear S`; Cartesian uses zero and rejects this flag.
Require `N ≥ 2`; default to `--recon first --limiter none --time fe --final-time 0.5 --cfl 0.25`.
Barth–Jespersen requires `--recon muscl`. Require finite `T > 0` and finite `0 < C ≤ 1`.
Use the existing output and snapshot options. Reject invalid combinations and certification budgets.
Preserve existing scalar and Euler fixture outputs and the existing periodic scalar outputs byte for byte.
Document the Burgers options and diagnostics in the [run-output guide](../docs/guides/run-output.md).

At the start of each timestep compute `A = maxₖ |uₖ|` from the current cell means and
`rate = A (|1 − s| + 1) / q`. Choose `dt = min(T − t, C / rate)` when the rate is positive, and
`dt = T − t` for the all-zero field. Supply this single clipped `dt` to the chosen integrator.
Fail on invalid geometry, nonfinite stage inputs or outputs, invalid rates, or nonpositive, nonfinite
or nonadvancing timesteps. In particular a zero computed rate with a nonzero field is an invalid rate.
Record the start-of-step diagnostic `dt * rate` with the usual amount, zero boundary rate, and provenance.
This policy sets a reproducible timestep from cell means. A bound on reconstructed stage Courant
numbers or stability is outside its scope.

Use logical coordinates `ξ = x − s y`, `η = y` and phase `z = ξ + η` modulo one. Set
`w₀(z) = 1 + sin(2πz)/4`. Initialize with exact cell means evaluated in binary64, given by
`1 + (sin(πq)/(πq))² sin(2πz_c)/4` at each cell's logical center phase `z_c`.
This profile supplies the initial condition for both studies. Add a native regression for the three
modes and integrators on both mesh families, including a one-step control, analytic initial means,
final-time clipping, finite outputs and rejection of invalid options.

- **Empirical smooth study.** Use `s = 0, 1/2`, `N = 16,32,64,128`, SSPRK3, `C = 1/4`, `T = 1/8`,
  and all three reconstruction modes. The smooth exact solution is `w(t,z) = w₀(a)` with
  `z = a + (2 − s)t w₀(a)` on the lifted line. The first characteristic crossing is at
  `2/(π |2 − s|)` for `s ≠ 2`, and the profile is stationary for `s = 2`. For comparison integrate
  the characteristic solution against the triangular weight `(q − |r|)/q²` on `r ∈ [−q,q]` at
  `z = z_c + r`. This is the exact cell-mean integral because the shear has determinant one and
  the phase is the sum of the two uniform logical coordinates. Evaluate it by bracketed inversion
  and quadrature split at `r = 0`. Check that increasing quadrature accuracy leaves reported errors
  unchanged at their reported precision. Report volume-weighted L¹, L∞ and observed rates versus
  the accepted edge scale `q√(1+s²)` within each family and method.
- **Empirical shock-forming run.** Use `s = 1/2`, `N = 64`, MUSCL with Barth–Jespersen, SSPRK3,
  `C = 1/4` and `T = 3/4` to pass the first crossing time. Record saved frames before and after the
  crossing. Use the [existing VTK exporter](../tools/export_vtk.py) for the selected snapshots and render
  the saved cell data as 2D frames. Treat the results qualitatively.
  Only use smooth characteristic reference data before the crossing.

Record enough inputs, commands and revision provenance to reproduce both studies. PDE convergence,
entropy, a maximum principle or order preservation for updated means, binary64 error bounds,
boundaries, Euler changes and `fv2d --case` are outside the proposed freeze.
