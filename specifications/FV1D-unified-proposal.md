# FV1D-U proposal — shared numerical options for Burgers and Euler

Status: awaiting independent contract freeze.

The owner decision of 2026-12-01 calls for the same reconstruction, time integration and timestep interface for Burgers and Euler. This proposal covers the exact-real periodic finite-volume kernels. It extends the [first-order](FV1D-proposal.md), [graded-array](FV1D-nonuniform-array-proposal.md), [Euler trace](FV1D-euler-traces-proposal.md) and [WENO](FV1D-WENO-reconstruction-proposal.md) scopes. The [reconstruction variable decision](#reconstruction-variable-decision) records the owner's choice for Euler.

## Current options and refinement coverage

The [driver](../FVMain.lean) exposes first order, all six MUSCL limiters and WENO-JS5 for Burgers with SSPRK3.
For Euler it exposes first order, MUSCL minmod and WENO-JS5 with Forward Euler. Each driver's spatial choices
can run with an implicit uniform mesh or explicit cell widths. The executable kernel coverage below also includes
array entry points available independently of the driver.

The table reports exact-real **step refinement**. Accepted IDs come from the
[uniform array](FV1D-array-results.json), [graded array](FV1D-nonuniform-array-results.json),
[WENO and reconstructed Euler](FV1D-WENO-reconstruction-results.json), [Burgers E0](Burgers-E0-results.json)
and [Burgers E0c](Burgers-E0c-results.json) result maps. In particular, E0-S and E0c-S include the uniform array
SSPRK2 declarations even where the trusted bridge samples SSPRK3. FVNA-M binds all three graded MUSCL steps.
[B2](Burgers-B2-results.json) and [B3b](Burgers-B3b-results.json) give mathematical SSP and limiter results.
[FVT](FV1D-euler-traces-results.json) binds trace properties. The [FV1D map](FV1D-results.json) gives the
first-order mathematical results. The table uses the bindings for whole array steps.

For WENO on the implicit uniform mesh, the accepted call supplies a replicated width array. G-P identifies
its equal-width WENO trace with the uniform formula. The same replicated-width convention applies to
reconstructed Euler minmod, where the rescaling factors reduce to one. For strictly explicit widths the WENO
entries use the accepted graded formula. Proposed IDs are U-L, U-S and U-B.

| Model | Reconstruction | Integrator | Mesh | Exact-real step refinement |
|---|---|---|---|---|
| Burgers | First order | FE | Implicit uniform | FVA-B, E0-S |
| Burgers | First order | FE | Explicit widths | FVNA-F |
| Burgers | First order | SSPRK2 | Implicit uniform | E0-S |
| Burgers | First order | SSPRK2 | Explicit widths | U-B |
| Burgers | First order | SSPRK3 | Implicit uniform | E0-S |
| Burgers | First order | SSPRK3 | Explicit widths | U-B |
| Burgers | MUSCL `none` | FE | Implicit uniform | E0c-S |
| Burgers | MUSCL `none` | FE | Explicit widths | FVNA-M |
| Burgers | MUSCL `none` | SSPRK2 | Implicit uniform | E0c-S |
| Burgers | MUSCL `none` | SSPRK2 | Explicit widths | FVNA-M |
| Burgers | MUSCL `none` | SSPRK3 | Implicit uniform | E0c-S |
| Burgers | MUSCL `none` | SSPRK3 | Explicit widths | FVNA-M |
| Burgers | MUSCL `minmod` | FE | Implicit uniform | E0c-S |
| Burgers | MUSCL `minmod` | FE | Explicit widths | FVNA-M |
| Burgers | MUSCL `minmod` | SSPRK2 | Implicit uniform | E0c-S |
| Burgers | MUSCL `minmod` | SSPRK2 | Explicit widths | FVNA-M |
| Burgers | MUSCL `minmod` | SSPRK3 | Implicit uniform | E0c-S |
| Burgers | MUSCL `minmod` | SSPRK3 | Explicit widths | FVNA-M |
| Burgers | MUSCL `mc` | FE | Implicit uniform | E0c-S |
| Burgers | MUSCL `mc` | FE | Explicit widths | FVNA-M |
| Burgers | MUSCL `mc` | SSPRK2 | Implicit uniform | E0c-S |
| Burgers | MUSCL `mc` | SSPRK2 | Explicit widths | FVNA-M |
| Burgers | MUSCL `mc` | SSPRK3 | Implicit uniform | E0c-S |
| Burgers | MUSCL `mc` | SSPRK3 | Explicit widths | FVNA-M |
| Burgers | MUSCL `superbee` | FE | Implicit uniform | E0c-S |
| Burgers | MUSCL `superbee` | FE | Explicit widths | FVNA-M |
| Burgers | MUSCL `superbee` | SSPRK2 | Implicit uniform | E0c-S |
| Burgers | MUSCL `superbee` | SSPRK2 | Explicit widths | FVNA-M |
| Burgers | MUSCL `superbee` | SSPRK3 | Implicit uniform | E0c-S |
| Burgers | MUSCL `superbee` | SSPRK3 | Explicit widths | FVNA-M |
| Burgers | MUSCL `vanleer` | FE | Implicit uniform | E0c-S |
| Burgers | MUSCL `vanleer` | FE | Explicit widths | FVNA-M |
| Burgers | MUSCL `vanleer` | SSPRK2 | Implicit uniform | E0c-S |
| Burgers | MUSCL `vanleer` | SSPRK2 | Explicit widths | FVNA-M |
| Burgers | MUSCL `vanleer` | SSPRK3 | Implicit uniform | E0c-S |
| Burgers | MUSCL `vanleer` | SSPRK3 | Explicit widths | FVNA-M |
| Burgers | MUSCL `vanalbada` | FE | Implicit uniform | E0c-S |
| Burgers | MUSCL `vanalbada` | FE | Explicit widths | FVNA-M |
| Burgers | MUSCL `vanalbada` | SSPRK2 | Implicit uniform | E0c-S |
| Burgers | MUSCL `vanalbada` | SSPRK2 | Explicit widths | FVNA-M |
| Burgers | MUSCL `vanalbada` | SSPRK3 | Implicit uniform | E0c-S |
| Burgers | MUSCL `vanalbada` | SSPRK3 | Explicit widths | FVNA-M |
| Burgers | WENO-JS5 | FE | Implicit uniform | B-F + G-P |
| Burgers | WENO-JS5 | FE | Explicit widths | B-F |
| Burgers | WENO-JS5 | SSPRK2 | Implicit uniform | U-B |
| Burgers | WENO-JS5 | SSPRK2 | Explicit widths | U-B |
| Burgers | WENO-JS5 | SSPRK3 | Implicit uniform | B-3 + G-P |
| Burgers | WENO-JS5 | SSPRK3 | Explicit widths | B-3 |
| Euler | First order | FE | Implicit uniform | FVA-E |
| Euler | First order | FE | Explicit widths | FVNA-F |
| Euler | First order | SSPRK2 | Implicit uniform | U-S |
| Euler | First order | SSPRK2 | Explicit widths | U-S |
| Euler | First order | SSPRK3 | Implicit uniform | U-S |
| Euler | First order | SSPRK3 | Explicit widths | U-S |
| Euler | MUSCL `none` | FE | Implicit uniform | U-L |
| Euler | MUSCL `none` | FE | Explicit widths | U-L |
| Euler | MUSCL `none` | SSPRK2 | Implicit uniform | U-L + U-S |
| Euler | MUSCL `none` | SSPRK2 | Explicit widths | U-L + U-S |
| Euler | MUSCL `none` | SSPRK3 | Implicit uniform | U-L + U-S |
| Euler | MUSCL `none` | SSPRK3 | Explicit widths | U-L + U-S |
| Euler | MUSCL `minmod` | FE | Implicit uniform | E-F |
| Euler | MUSCL `minmod` | FE | Explicit widths | E-F |
| Euler | MUSCL `minmod` | SSPRK2 | Implicit uniform | U-S |
| Euler | MUSCL `minmod` | SSPRK2 | Explicit widths | U-S |
| Euler | MUSCL `minmod` | SSPRK3 | Implicit uniform | U-S |
| Euler | MUSCL `minmod` | SSPRK3 | Explicit widths | U-S |
| Euler | MUSCL `mc` | FE | Implicit uniform | U-L |
| Euler | MUSCL `mc` | FE | Explicit widths | U-L |
| Euler | MUSCL `mc` | SSPRK2 | Implicit uniform | U-L + U-S |
| Euler | MUSCL `mc` | SSPRK2 | Explicit widths | U-L + U-S |
| Euler | MUSCL `mc` | SSPRK3 | Implicit uniform | U-L + U-S |
| Euler | MUSCL `mc` | SSPRK3 | Explicit widths | U-L + U-S |
| Euler | MUSCL `superbee` | FE | Implicit uniform | U-L |
| Euler | MUSCL `superbee` | FE | Explicit widths | U-L |
| Euler | MUSCL `superbee` | SSPRK2 | Implicit uniform | U-L + U-S |
| Euler | MUSCL `superbee` | SSPRK2 | Explicit widths | U-L + U-S |
| Euler | MUSCL `superbee` | SSPRK3 | Implicit uniform | U-L + U-S |
| Euler | MUSCL `superbee` | SSPRK3 | Explicit widths | U-L + U-S |
| Euler | MUSCL `vanleer` | FE | Implicit uniform | U-L |
| Euler | MUSCL `vanleer` | FE | Explicit widths | U-L |
| Euler | MUSCL `vanleer` | SSPRK2 | Implicit uniform | U-L + U-S |
| Euler | MUSCL `vanleer` | SSPRK2 | Explicit widths | U-L + U-S |
| Euler | MUSCL `vanleer` | SSPRK3 | Implicit uniform | U-L + U-S |
| Euler | MUSCL `vanleer` | SSPRK3 | Explicit widths | U-L + U-S |
| Euler | MUSCL `vanalbada` | FE | Implicit uniform | U-L |
| Euler | MUSCL `vanalbada` | FE | Explicit widths | U-L |
| Euler | MUSCL `vanalbada` | SSPRK2 | Implicit uniform | U-L + U-S |
| Euler | MUSCL `vanalbada` | SSPRK2 | Explicit widths | U-L + U-S |
| Euler | MUSCL `vanalbada` | SSPRK3 | Implicit uniform | U-L + U-S |
| Euler | MUSCL `vanalbada` | SSPRK3 | Explicit widths | U-L + U-S |
| Euler | WENO-JS5 | FE | Implicit uniform | E-F + G-P |
| Euler | WENO-JS5 | FE | Explicit widths | E-F |
| Euler | WENO-JS5 | SSPRK2 | Implicit uniform | U-S |
| Euler | WENO-JS5 | SSPRK2 | Explicit widths | U-S |
| Euler | WENO-JS5 | SSPRK3 | Implicit uniform | U-S |
| Euler | WENO-JS5 | SSPRK3 | Explicit widths | U-S |

## Shared hypotheses and stage convention

Use a nonempty array of length `n` on a fixed periodic grid, with indices modulo `n` and repeated periodic
indices on stencils wider than the grid. An explicit width array has length `n` and every entry is positive.
An implicit mesh supplies one positive width `dx`, with mathematical weights `w[i] = dx`. Use a common
prescribed real `dt ≥ 0` for all stages of a step. Euler uses ideal-gas `γ > 1` and
`q = (ρ, m, E)`, with M1 admissibility `ρ > 0` and `p = (γ − 1)(E − m²/(2ρ)) > 0`.
WENO-JS5 uses `ε > 0`. These conditions impose no mesh-ratio bound.

Let `F(U)` denote one Forward Euler evaluation with fixed method, widths and `dt`.
In the following equations all linear combinations act cellwise and, for Euler, componentwise.

```text
Y1 = F(U0)
Z2 = F(Y1)
SSPRK2(U0) = (U0 + Z2)/2

Y2 = (3/4) U0 + (1/4) Z2
Z3 = F(Y2)
SSPRK3(U0) = (1/3) U0 + (2/3) Z3
```

Evaluate traces and face speeds using the current input of each evaluation of `F`: `U0`, `Y1` and, for
SSPRK3, `Y2`. Face `i` takes the right trace of cell `i` and the left trace of cell `i+1`. Its Rusanov
flux uses the maximum endpoint speed `|m/ρ| + sqrt(γ p/ρ)` for Euler, or `|u|` for Burgers. The update of cell
`i` uses that single shared face flux with coefficient `−dt/w[i]` on the outgoing-minus-incoming difference.

## U-L — Euler MUSCL limiter family

Proposed executable targets in `CFDLean.Exec.FV1D` are `eulerMusclCell` and `eulerMusclStep`, with exact-real
targets `realEulerMusclPair` and `realEulerMusclReconstruction` in the same namespace. Use the existing
[`CFDLean.Exec.Limiter`](../CFDLean/Exec/LimiterKernel.lean) and `limiterSlope` on each conservative component.
For the owner `i`, write `l=i−1` and `r=i+1`. For each conservative component `v`, compute
`a = 2w[i](v[i]−v[l])/(w[l]+w[i])`, `b = 2w[i](v[r]−v[i])/(w[i]+w[r])` and
`s = limiterSlope L a b`. The two raw components are `v[i]−s/2` and `v[i]+s/2` in that order. The existing
`selectEulerPair` keeps both raw Euler vectors if both pass the strict density and pressure test. If either fails,
it returns the owner mean twice.

- Over the reals the executable pair equals the mathematical pair componentwise for each index and limiter.
  The mathematical slope is `L.slopeFn` on the same rescaled differences. The executable Forward Euler step
  agrees in size and in every component with the oriented mathematical Rusanov update using those pairs.
  The step conserves all three width-weighted totals. The step refinement uses admissible input means.
- The executable minmod specialization agrees by definitional equality with the accepted
  `eulerCell .minmod` if the width arithmetic, `Scalar.minmod` reduction and paired selection use the accepted
  expression order. Use this expression order in the proposed kernel. The bridge to the independent mathematical
  reconstruction is a proved equality. The step uses the same `reconstructedStep` with that cell callback,
  which gives the accepted minmod update.
- For every limiter, an admissible owner mean suffices for both selected traces of that owner to be admissible.
  Therefore admissible means throughout an array give admissible oriented face traces. Each limiter returns
  zero for two zero differences, so both traces and the one-step update preserve an admissible constant state.
  Pair refinement and the two trace properties use the shared mesh and Euler hypotheses and require no WENO parameter.

## U-S — Euler SSP composition

Proposed executable targets in `CFDLean.Exec.FV1D` are `eulerSsprk2Step` and `eulerSsprk3Step` with a
componentwise array blend of unchanged length. Use the shared `Time.SSP.ssprk2` and `Time.SSP.ssprk3`
on periodic real Euler fields as the mathematical binding, parameterized by the corresponding exact-real
Forward Euler operator.

- **Refinement.** With the shared hypotheses and all means admissible at every Forward Euler input,
  the executable results represent the mathematical SSP results in shape and every component. Compose the
  accepted first-order `stepArray` or `nonuniformStepArray` with the Euler model for implicit or explicit widths,
  respectively. Use E-F for the accepted reconstructed Euler minmod and WENO Forward Euler steps and U-L for
  the limiter family. For reconstructed implicit uniform steps supply the replicated `dx` widths.
- **Totals and constants.** Each evaluated Forward Euler stage, each Shu–Osher blend and the final output
  have the initial `Σᵢ w[i] ρ[i]`, `Σᵢ w[i] m[i]` and `Σᵢ w[i] E[i]`. With an admissible constant
  initial field, every stage and the output equal it. Use the shared hypotheses and the refinement hypotheses
  for the conservation statement. An admissible constant input alone suffices for constant preservation.
- **Stage traces.** At any Forward Euler input whose means are admissible, both face traces are admissible.
  First-order traces are the stage means themselves. U-L and E-A supply the paired selection guarantee
  for reconstructed traces. This statement is local to the current stage and places no requirement on outputs of
  other stages.

## U-B — missing Burgers SSP array bindings

Proposed executable targets in `CFDLean.Exec` are `burgersNonuniformSsprk2`, `burgersNonuniformSsprk3`
and `burgersWenoSsprk2`. Compose the existing `FV1D.nonuniformStepArray FV1D.burgers` or `burgersWenoStep`
and scalar array blends with the formulas above. Over the reals, the arrays represent the corresponding
`Time.SSP` step on the same mathematical first-order or graded WENO operator in every cell, preserve
the width-weighted sum at every stage and preserve constants. Use the shared periodic, width and fixed-timestep
hypotheses and `ε > 0` for WENO. The implicit uniform WENO entry uses equal-width specialization. The
first-order explicit-width SSPRK3 driver composition already runs and receives this binding through the new
kernel target. B-F and B-3 already bind the WENO Forward Euler and SSPRK3 operators, respectively.

## Type stability and shared interface

Preserve [the pinned types](../evidence/raw-types.json) and all accepted declarations. In particular,
[`CFDLean.Exec.FV1D.EulerReconstruction`](../CFDLean/Exec/EulerReconstruction.lean) retains its original
`.minmod` and `.weno` constructors. Define the targets above alongside them. Use a new shared `ReconstructionOption` with cases for first order,
MUSCL with an existing `Limiter`, and WENO-JS5 with a regularization parameter. Use a new shared `TimeIntegrator`
with FE, SSPRK2 and SSPRK3. Both model entry points take these same selectors, the implicit-width or
explicit-width mesh input, and the prescribed `dt`. Use compatibility dispatch to the accepted FE, WENO
and scalar SSP definitions where their entries exist. Reuse the pinned WENO implementation and exact-real binding
for both Euler meshes. The compatibility statements for minmod and shared widths keep the old and new entry
points aligned. Driver flags, parsing and timestepping policy are planned for PR-U1a.

## Exact controls

Run [the independent Fraction oracle](../benchmarks/ReviewCases/fv1d_unified_oracle.py) with
`python3 benchmarks/ReviewCases/fv1d_unified_oracle.py`. Indices in the output start at zero. Each step prints
the means and weighted totals at every FE evaluation and Shu–Osher blend. The following checkpoints give
rational expected outputs.

| Control | Inputs | Expected output |
|---|---|---|
| Physical contact (U-L, U-S) | Widths `(320/121, 105/169, 320/121, 105/169)`, `γ=2`, `dt=53760/173641`. Densities `(64/169, 441/121, 64/169, 441/121)`, `m=0`, `E=1/2`. FE and both SSP schemes for first order and every limiter. | All totals `(133570/20449, 0, 66785/20449)`. `Y1=Z2` has density 1 throughout. SSPRK2 ends with alternating densities `(233/338, 281/121)`. SSPRK3 uses alternating `Y2` densities `(361/676, 361/121)` and ends with `(4777/6422, 14417/6897)`. Momentum and energy stay `0` and `1/2`. All stages avoid fallback. |
| Smooth fixed-speed sweep (U-L, U-S) | Widths `(1, 3/2, 1, 1/2)`, densities `(1, 5/4, 1, 3/4)`, `m=0`, `E=1`, `γ=2`, `dt=1/32`, prescribed face dissipation speed 2. First order and all six limiters with FE and both SSP schemes. | All totals `(17/4, 0, 4)`. Cell 1 density after the first FE evaluation in method order first, none, minmod, mc, superbee, vanleer, vanalbada is `(119/96, 1793/1440, 199/160, 1793/1440, 359/288, 239/192, 677/544)`. All stages avoid fallback. |
| Fallback through SSPRK3 (U-L, U-S) | Widths `(1, 1, 1, 2)`, means `((1,−3,5),(1,−2,3),(1,−1,3),(1,−1,3))`, `γ=2`, `dt=1/1024`, prescribed dissipation speed 5 and minmod. | Fallback at cell 1 in each of the three FE evaluations. Totals `(5, −8, 17)` throughout. `Y1[1]=(1023/1024,−2045/1024,6143/2048)`. |
| Pinned minmod trace (U-L) | Unit widths on the first three means of the fallback control, `γ=2`, owner 1. See [FVT lines 11–20](../benchmarks/ReviewCases/EulerTraces.lean#L11-L20) and [reconstructed Euler lines 9–18](../benchmarks/ReviewCases/EulerReconstructedStep.lean#L9-L18). | Raw pressures `(−1/8, 15/8)`. Selected pair `((1,−2,3),(1,−2,3))`. |
| Constant Euler (U-L, U-S) | Uniform unit widths and explicit widths `(1, 3/2, 1, 1/2)`, every mean `(7,7,16)`, `γ=7/5`, `dt=1/16`, `ε=1`. Both SSP schemes for first order, all limiters and WENO. | Every stage equals the initial field, with totals `(28,28,64)` on each mesh and no fallback. |
| Scalar first order and WENO (U-B) | Widths `(1, 3/2, 1, 1/2)` and unit widths, data `(0,1/4,0,−1/4)`, `dt=1/16`, `ε=1`. First-order SSPRK2/3 and WENO SSPRK2. | Weighted totals `1/4` and `0`, respectively, at every stage. For graded first-order SSPRK2 the final cell 0 is `47/2359296`. For uniform WENO SSPRK2, `Y1[1]=13101135240449/52528384210400` and cells 1 and 3 of the final field are exact negatives of one another. The oracle prints all final fractions on both meshes. |

The accepted trace controls stop before the flux. For the physical contact, pressure is `1/2` throughout and
the input densities at every FE evaluation are rational squares, so the exact sound speeds are rational.
The alternating contact averages can be realized by a smooth periodic positive density profile with zero velocity
and constant pressure. The smooth fixed-speed and fallback controls independently exercise nonzero slopes and
selection without requiring square radicands. The constant control evaluates the physical sound speed for a second
value of `γ`. The prescribed-speed cases use the physical flux with a prescribed Rusanov dissipation coefficient.

## Reconstruction variable decision

On 2026-12-01 the owner chose componentwise conservative variables `(ρ,m,E)` as the starting point for Euler.
This continues the accepted E-T reconstruction and uses the paired admissibility fallback.

- **Primitive variables `(ρ,u,p)` — not proposed.** Primitive-variable MUSCL can explicitly keep the velocity
  and pressure slopes zero at an equilibrium contact. That is a direct way to protect pressure–velocity
  equilibrium when the reconstruction uses different weights for different components. See [van Leer, *A second-order sequel to Godunov's method* (1979)](https://doi.org/10.1016/0021-9991(79)90145-1) and
  [Toro, *Riemann Solvers and Numerical Methods for Fluid Dynamics*, 3rd ed. (2009)](https://doi.org/10.1007/b79761).
- **Local characteristic variables — not proposed.** Characteristic reconstruction is a standard ENO/WENO
  approach for systems and can reduce oscillations. See
  [Harten, Engquist, Osher & Chakravarthy, *Uniformly high order accurate essentially non-oscillatory schemes, III* (1987)](https://doi.org/10.1016/0021-9991(87)90031-3),
  [Jiang & Shu, *Efficient implementation of weighted ENO schemes*, JCP 126 (1996)](https://doi.org/10.1006/jcph.1996.0130)
  and [Qiu & Shu, *On the construction, comparison, and local characteristic decomposition for high-order central WENO schemes*, JCP 183 (2002)](https://doi.org/10.1006/jcph.2002.7191).
  A characteristic implementation could reuse the library's [Roe eigenstructure](../CFDLean/Physics/Roe/Spectral.lean).
- **Continuous scaling toward the mean — not proposed.** A common factor in `[0,1]` could scale trace
  deviations toward the admissible mean, generalizing the paired keep-or-revert rule. See
  [Zhang & Shu, *On positivity-preserving high order discontinuous Galerkin schemes for compressible Euler equations on rectangular meshes*, JCP 229 (2010)](https://www.sciencedirect.com/science/article/pii/S0021999110004535).

The finite-volume update remains conservative for each variable choice when traces are supplied to a shared
conservative numerical flux at each face.

## Exclusions

Updated-cell-mean positivity lies outside FV1D-U. [First-order FVP](FV1D-positivity-results.json) is the
existing Euler update-positivity result under its own hypotheses. FV1D-U excludes Euler TVD and maximum
principles, CFL theorems, order of accuracy, driver timestep selection and CLI policy, machine arithmetic,
and primitive or characteristic reconstruction. Cases, the expression language, 2D and the median-dual line
also lie outside this milestone.

Independent review is requested to freeze the claims, their hypotheses, the binding targets and the controls.
