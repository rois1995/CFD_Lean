# MD-BURGERS-2D proposal for periodic Burgers

**Decision requested.** Independently freeze MD-BURGERS-2D-C/K/R/Z/E/S and the driver requirements at the reviewed
proposal revision. Base `49145dc33c8c0eb490ab1dc7830247561d16566e`. Reuse the accepted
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

## Native schema version 2

Extend the [periodic case route](MD-muscl-exec-driver-amendment-1.md) and
[case-file schema](../docs/guides/case-files.md#periodic-2d-schema-version-2). Select Burgers with
`"model": {"name": "burgers"}`. The physical and numerical fluxes are specified above. The direction
`(1,1)` is fixed and the model has no parameters. A Burgers case rejects `model.velocity`.

Use `mesh.kind: "periodic-2d"`, `mesh.cells: N` cells per direction, and optional finite `mesh.shear: s`
(default zero). Retain the schema's geometry, cell-count and sampling limits. Read
`initial_condition.u` in physical coordinates `x,y` using the existing `center`, `gauss` or `composite`
sampling. Optional `exact_solution.u` also accepts `t` and uses the existing reference sampling and output.
Use `scheme.reconstruction: "first-order"` with no limiter field or `"muscl"` with
`scheme.limiter: "none"` (default) or `"barth-jespersen"`.

Use `fv2d --case FILE [--cells N] [--snapshot-every K] [--dump] [--output DIR]`, including the existing
override semantics. Extend `caseCheck` to validate and report the Burgers model and sampled fields.
Preserve existing periodic advection output and the pinned fixture runs byte for byte.

## Timestep and stage checks

Let `q = 1/N` and `Vₖ = q²`. For an FE input `v`, reconstruct the selected ordered face pairs from
`v`, then use the very same `α_f(v)` from the Rusanov transfer for the speed check. Put

```text
rateₖ(v) = (Σ over the four faces incident to k of α_f(v)) / (2 Vₖ)
speed(v) = q maxₖ rateₖ(v)
ν(v, dt) = dt * speed(v) / q.
```

Sum over incident face records even when opposite labels coincide. Both cells use the coefficient
from the same face pair. The factor of two pairs the two sides of each logical direction. For a
constant field `K`, this gives `speed = |K| (|1 − s| + 1)`. The formula uses the local projected
dissipation of the selected reconstruction.

Use `time.integrator: "fe" | "ssprk2" | "ssprk3"` and the shared `time` schema. Write
`C = time.cfl` and `C_max = time.cfl_max` (default 1), with finite `0 < C ≤ C_max`.
The planning speed is `speed(u₀)` computed from the sampled initial means with the selected
reconstruction. For positive speed the initial cap is `dt₀ = C q / speed(u₀)`.

- With fixed policy (the default) and `time.final_time: T`, take `max(1, ceil(T / dt₀))` equal steps
  of length `T` divided by that count. With zero initial speed take one step to `T`.
- With fixed policy and positive `time.steps`, take that many steps of length `dt₀`.
  Zero initial speed requires a final-time target for a positive step count. Fixed zero steps
  validate and save the initial state at time zero with no FE call.
- With adaptive policy, require `time.final_time: T`. For each timestep, recompute the cap
  `C q / speed(u)` from the current input and clip to the remaining time. Zero speed uses the
  remaining time. Keep that timestep for the entire SSP step. All schedules use the shared
  `10^9` step cap and reject nonfinite, nonpositive or nonadvancing timesteps for actual steps.

At every FE input, validate the cell states, reconstructed traces and dissipation coefficients for
finiteness, then recompute `speed(v)` and the effective CFL from that FE input. This includes the
first two stages and the blended input `w` when the selected SSP method uses them. Check the final
state for finiteness before saving a completed step. Use the existing driver stop rule, which
reports the failing step and stage and exits 2 on invalid stage data or a CFL above `C_max`,
with the existing binary64 comparison allowance of `1e-12` relative. Keep diagnostics and
snapshots from the last successful step on a stage stop and leave the completion manifest absent.
These checks define driver behavior. Stability and bounds on updated means are outside their scope.

Use the existing run writer. Record case provenance and resolved parameters, the Rusanov flux,
scheme and schedule, planning CFL and stop threshold, per-step maximum effective CFL, and the
usual amount and zero boundary rate. Report the maximum stage CFL and the count of FE inputs
above the planning CFL in `run_summary` using the existing convention. In `exact_real_refinement`
record MD-BURGERS-2D-C, MD-BURGERS-2D-K, MD-BURGERS-2D-R and MD-BURGERS-2D-E for every
combination. Add MD-BURGERS-2D-S for SSPRK2 and SSPRK3. MD-BURGERS-2D-Z is the auxiliary
zero-factor reduction. The refinement field identifies exact-real results.

## Native regression and empirical studies

Commit the benchmark inputs as schema version 2 cases and document the new model in the
[case-file guide](../docs/guides/case-files.md#periodic-2d-schema-version-2) and
[run-output guide](../docs/guides/run-output.md). The native regression covers both meshes, all
three reconstruction modes and integrators, fixed-step and fixed-final-time schedules, adaptive
clipping and zero steps, invalid cases, and a CFL stop triggered at a later SSP stage.
Compare a nonconstant one-step control against an independently evaluated update within
`2e-13` absolute per cell. Verify the manifest claims, stop diagnostics and preservation of the
existing advection and fixture regressions.

Use the phase `z = x − s*y + y` modulo one and profile `w₀(z) = 1 + sin(2πz)/4`. Encode it as
`1 + sin(2*pi*(x - s*y + y))/4`, with the case constant `s` equal to `mesh.shear`, and use
eight-by-eight Gauss sampling. For the study grids, check the sampled initial means against
`1 + (sin(πq)/(πq))² sin(2πz_c)/4` within `5e-15` absolute, with `z_c` the logical
cell-center phase. The characteristic relation is `z = a + (2 − s)t w₀(a)` on the lifted
line. Its first crossing is at `2/(π |2 − s|)` for `s ≠ 2`. The smooth solution for the
study profile needs an implicit inversion outside the case expression language. Omit
`exact_solution` in these benchmark cases.

- **Empirical smooth self-convergence.** Commit six cases, one per combination of
  `s = 0, 1/2` and first order, unlimited MUSCL and Barth–Jespersen. Use SSPRK3,
  adaptive `time.cfl = 1/4`, `time.cfl_max = 1` and `time.final_time = 1/8`,
  before crossing on either mesh. Run `N = 16,32,64,128` at the same final time. Extend
  [the periodic study tool](../tools/periodic_convergence.py) to select nested-grid self
  comparison when a Burgers case has no exact solution. For each adjacent doubling,
  volume-average the four fine means covering each coarse cell in the same logical mesh
  and compare against that coarse run. Require nested doubling within a series.
  Report volume-weighted L¹, L∞ and observed rates versus `q√(1+s²)` from successive
  comparisons. Keep the existing exact-solution comparison when a case supplies one.
  For recorded study replay, use `1e-12` absolute for each reported norm and `1e-9`
  absolute for each reported order. These tolerances compare recorded measurements.
- **Empirical shock-forming run.** Commit a sheared `s = 1/2` case with `N = 64`,
  Barth–Jespersen MUSCL, SSPRK3, adaptive `time.cfl = 1/4`, `time.cfl_max = 1`
  and `time.final_time = 3/4`. Save snapshots before and after the crossing.
  Export the selected snapshots with the [existing VTK exporter](../tools/export_vtk.py)
  and render the saved cell data as 2D frames. Treat the results qualitatively.

Use the established command forms, for example:

```sh
fv2d --case cases/burgers2d-sine-sheared-bj.json --cells 32 --output runs/burgers2d-smooth
python3 tools/periodic_convergence.py runs/burgers2d-study --case cases/burgers2d-sine-sheared-bj.json --resolutions 16,32,64,128
fv2d --case cases/burgers2d-shock-sheared-bj.json --cells 64 --snapshot-every 20 --output runs/burgers2d-shock
```

Record case files, run commands and revision provenance. The study has no convergence-rate pass
condition. PDE convergence, entropy, updated-mean maximum principles or order preservation,
2D certificates, binary64 error bounds, non-periodic domains, unstructured case meshes, Euler
changes and fixture route changes are outside the proposed freeze.
