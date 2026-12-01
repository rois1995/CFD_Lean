# FV1D-U proposal — shared numerical options for Burgers and Euler

Status: awaiting independent contract freeze.

The owner decision of 2026-12-01 calls for the same reconstruction, time integration and timestep interface for Burgers and Euler. This proposal is the record of that owner decision and covers the exact-real periodic finite-volume kernels. It extends the [first-order](FV1D-proposal.md), [graded-array](FV1D-nonuniform-array-proposal.md), [Euler trace](FV1D-euler-traces-proposal.md) and [WENO](FV1D-WENO-reconstruction-proposal.md) scopes. The [reconstruction variable decision](#reconstruction-variable-decision) records the owner's choice for Euler.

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
entries use the accepted graded formula. U-I applies the entries below to the shared interface.

| Model | Reconstruction | Integrator | Mesh | Exact-real step refinement |
|---|---|---|---|---|
| Burgers | First order | FE | Implicit uniform | FVA-B, E0-S |
| Burgers | First order | FE | Explicit widths | FVNA-F |
| Burgers | First order | SSPRK2 | Implicit uniform | E0-S |
| Burgers | First order | SSPRK2 | Explicit widths | U-B1 |
| Burgers | First order | SSPRK3 | Implicit uniform | E0-S |
| Burgers | First order | SSPRK3 | Explicit widths | U-B1 |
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
| Burgers | WENO-JS5 | SSPRK2 | Implicit uniform | U-B1 |
| Burgers | WENO-JS5 | SSPRK2 | Explicit widths | U-B1 |
| Burgers | WENO-JS5 | SSPRK3 | Implicit uniform | B-3 + G-P |
| Burgers | WENO-JS5 | SSPRK3 | Explicit widths | B-3 |
| Euler | First order | FE | Implicit uniform | FVA-E |
| Euler | First order | FE | Explicit widths | FVNA-F |
| Euler | First order | SSPRK2 | Implicit uniform | U-S1 |
| Euler | First order | SSPRK2 | Explicit widths | U-S1 |
| Euler | First order | SSPRK3 | Implicit uniform | U-S1 |
| Euler | First order | SSPRK3 | Explicit widths | U-S1 |
| Euler | MUSCL `none` | FE | Implicit uniform | U-L2 |
| Euler | MUSCL `none` | FE | Explicit widths | U-L2 |
| Euler | MUSCL `none` | SSPRK2 | Implicit uniform | U-L2 + U-S1 |
| Euler | MUSCL `none` | SSPRK2 | Explicit widths | U-L2 + U-S1 |
| Euler | MUSCL `none` | SSPRK3 | Implicit uniform | U-L2 + U-S1 |
| Euler | MUSCL `none` | SSPRK3 | Explicit widths | U-L2 + U-S1 |
| Euler | MUSCL `minmod` | FE | Implicit uniform | E-F |
| Euler | MUSCL `minmod` | FE | Explicit widths | E-F |
| Euler | MUSCL `minmod` | SSPRK2 | Implicit uniform | U-S1 |
| Euler | MUSCL `minmod` | SSPRK2 | Explicit widths | U-S1 |
| Euler | MUSCL `minmod` | SSPRK3 | Implicit uniform | U-S1 |
| Euler | MUSCL `minmod` | SSPRK3 | Explicit widths | U-S1 |
| Euler | MUSCL `mc` | FE | Implicit uniform | U-L2 |
| Euler | MUSCL `mc` | FE | Explicit widths | U-L2 |
| Euler | MUSCL `mc` | SSPRK2 | Implicit uniform | U-L2 + U-S1 |
| Euler | MUSCL `mc` | SSPRK2 | Explicit widths | U-L2 + U-S1 |
| Euler | MUSCL `mc` | SSPRK3 | Implicit uniform | U-L2 + U-S1 |
| Euler | MUSCL `mc` | SSPRK3 | Explicit widths | U-L2 + U-S1 |
| Euler | MUSCL `superbee` | FE | Implicit uniform | U-L2 |
| Euler | MUSCL `superbee` | FE | Explicit widths | U-L2 |
| Euler | MUSCL `superbee` | SSPRK2 | Implicit uniform | U-L2 + U-S1 |
| Euler | MUSCL `superbee` | SSPRK2 | Explicit widths | U-L2 + U-S1 |
| Euler | MUSCL `superbee` | SSPRK3 | Implicit uniform | U-L2 + U-S1 |
| Euler | MUSCL `superbee` | SSPRK3 | Explicit widths | U-L2 + U-S1 |
| Euler | MUSCL `vanleer` | FE | Implicit uniform | U-L2 |
| Euler | MUSCL `vanleer` | FE | Explicit widths | U-L2 |
| Euler | MUSCL `vanleer` | SSPRK2 | Implicit uniform | U-L2 + U-S1 |
| Euler | MUSCL `vanleer` | SSPRK2 | Explicit widths | U-L2 + U-S1 |
| Euler | MUSCL `vanleer` | SSPRK3 | Implicit uniform | U-L2 + U-S1 |
| Euler | MUSCL `vanleer` | SSPRK3 | Explicit widths | U-L2 + U-S1 |
| Euler | MUSCL `vanalbada` | FE | Implicit uniform | U-L2 |
| Euler | MUSCL `vanalbada` | FE | Explicit widths | U-L2 |
| Euler | MUSCL `vanalbada` | SSPRK2 | Implicit uniform | U-L2 + U-S1 |
| Euler | MUSCL `vanalbada` | SSPRK2 | Explicit widths | U-L2 + U-S1 |
| Euler | MUSCL `vanalbada` | SSPRK3 | Implicit uniform | U-L2 + U-S1 |
| Euler | MUSCL `vanalbada` | SSPRK3 | Explicit widths | U-L2 + U-S1 |
| Euler | WENO-JS5 | FE | Implicit uniform | E-F + G-P |
| Euler | WENO-JS5 | FE | Explicit widths | E-F |
| Euler | WENO-JS5 | SSPRK2 | Implicit uniform | U-S1 |
| Euler | WENO-JS5 | SSPRK2 | Explicit widths | U-S1 |
| Euler | WENO-JS5 | SSPRK3 | Implicit uniform | U-S1 |
| Euler | WENO-JS5 | SSPRK3 | Explicit widths | U-S1 |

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

## Binding targets and hypotheses

The rows below use these hypotheses and definitions.

- **Mesh** means the nonempty periodic array and positive aligned widths described above. An implicit width is supplied
  directly to the uniform kernels and replicated to length `n` for kernels that take width arrays.
- **Time** means one prescribed real `dt ≥ 0` for the whole step. **Gas** means `γ > 1`.
- **Regularization** means `ε > 0` for a WENO-JS5 selection. First order and MUSCL have no WENO parameter.
- **Admissible field** means every mean satisfies the strict M1 test at the given `γ`. **Admissible stage inputs**
  means `U0` and `Y1` for SSPRK2, and `U0`, `Y1` and `Y2` for SSPRK3. Each such array must be an
  admissible field. In the stage-local claim the test applies only to the input of the FE evaluation in question.
- **Weighted totals** are `Σᵢ w[i] q[i][k]` for each Euler component `k` and `Σᵢ w[i] u[i]` for Burgers.
  The statements use exact-real arithmetic.

### Euler MUSCL and SSP targets

Add `eulerMusclCell` and `eulerMusclStep` in `CFDLean.Exec.FV1D` with mathematical targets
`realEulerMusclPair` and `realEulerMusclReconstruction` in the same namespace. The componentwise backward
and forward slope inputs are exactly the accepted FVNA-M definitions [`CFDLean.Exec.nuBackDiff` and
`CFDLean.Exec.nuFwdDiff`](../CFDLean/Exec/NonuniformKernel.lean), applied to the array of one conservative
component at a time. For owner `i` and component `v`, with `l=i−1` and `r=i+1`, they are
`a = 2w[i](v[i]−v[l])/(w[l]+w[i])` and `b = 2w[i](v[r]−v[i])/(w[i]+w[r])`.
Apply the existing [`limiterSlope`](../CFDLean/Exec/LimiterKernel.lean) with `L : CFDLean.Exec.Limiter` to
get `s`. The two raw components are `v[i]−s/2` and `v[i]+s/2` in that order. The mathematical operator
uses `L.slopeFn` on those inputs. The existing `selectEulerPair` retains both raw Euler vectors when both
pass the strict density and pressure test and returns two copies of the owner mean otherwise.

Write `acceptedEulerReconstructedFE(method)` for the existing call to `reconstructedStep` with the Euler
model, half coefficient, prescribed timestep, widths, current array and the callback
`eulerCell method ε valid widths current`. Over the reals the callback uses `positiveState γ`; the
minmod case ignores `ε`. This notation refers to the accepted call and introduces no new definition.
To simplify U-L3, use the accepted minmod arithmetic expression order and the same validity predicate in
the executable definitions.

Add `eulerSsprk2Step` and `eulerSsprk3Step` in `CFDLean.Exec.FV1D`, with componentwise array blends.
Their FE operator is the one in the Euler FE routes below, evaluated afresh at each FE input. The mathematical
targets are the shared `Time.SSP.ssprk2` and `Time.SSP.ssprk3` applied to the corresponding exact-real
periodic Euler FE operator. Use FVA-E or FVNA-F for first order, E-F for the accepted minmod and WENO FE
operators, and U-L2 for the other limiters. U-L3 relates the accepted minmod route to the new limiter family.

### Burgers SSP targets

Add `burgersNonuniformSsprk2`, `burgersNonuniformSsprk3` and `burgersWenoSsprk2` in `CFDLean.Exec`.
Compose `FV1D.nonuniformStepArray FV1D.burgers` or `burgersWenoStep` with scalar array blends as specified
above. The mathematical targets are the corresponding `Time.SSP` compositions of the FVNA-F first-order
or B-F graded WENO operator. The explicit-width first-order SSPRK3 driver already uses this composition.

## Proposed obligations

Target names in the Euler rows are relative to `CFDLean.Exec.FV1D`; those in the Burgers rows are relative to
`CFDLean.Exec`. Targets are proposed names. Each joint RK2/RK3 statement applies separately to either order.

| ID | Hypotheses | Statement | Binding targets |
|---|---|---|---|
| U-L1 | Mesh, Gas, any limiter and in-range owner. | The executable selected pair equals the mathematical pair for both endpoints and all three components, using the exact-real validity test. | `eulerMusclCell_refines`, for `eulerMusclCell` and `realEulerMusclPair`. |
| U-L2 | Mesh, Time, Gas, any limiter and an admissible input field. | The executable MUSCL FE step agrees in length and every component with the oriented mathematical Rusanov step. | `eulerMusclStep_refines`, for `eulerMusclStep` and `realEulerMusclReconstruction`. |
| U-L3 | Common executable arithmetic, array, widths, model and validity arguments; any in-range owner for the pair equality. | `eulerMusclCell .minmod` equals `eulerCell .minmod` pointwise, and `eulerMusclStep .minmod` equals `acceptedEulerReconstructedFE(.minmod)` as an array, for any unused `ε`. Prove both equalities, by definitional equality where possible. | `eulerMusclCell_minmod`, `eulerMusclStep_minmod`. |
| U-L4 | Mesh, Gas, any limiter, an in-range owner and an admissible mean at that owner. | Both selected MUSCL traces of that owner are admissible. Applying the claim to every owner gives two admissible traces at every oriented face when all means are admissible. | `eulerMusclCell_admissible`, for `eulerMusclCell` and `selectEulerPair`. |
| U-L5 | Mesh, Gas, any limiter and an admissible constant field. Also Time for the FE statement. | Both selected endpoints equal the constant at each owner and the FE result is the same constant array. | `eulerMusclCell_constant`, `eulerMusclStep_constant`. |
| U-L6 | Mesh, Time, Gas and any limiter over the reals. | The MUSCL FE step preserves each of the three weighted totals on every real input array of matching length. | `eulerMusclStep_weightedTotals`, for `eulerMusclStep`. |
| U-S1 | Mesh, Time, Gas, Regularization and admissible stage inputs. | The Euler SSP result represents the selected mathematical SSP operator in length and all three components. | `eulerSsprk2Step_refines`, `eulerSsprk3Step_refines`. |
| U-S2 | Mesh, Time, Gas and Regularization over the reals. | Each FE output, each Shu–Osher blend and the final output have the initial three weighted totals for every real input array of matching length. | `eulerSsprk2Stages_weightedTotals`, `eulerSsprk3Stages_weightedTotals`. |
| U-S3 | Mesh, Time, Gas, Regularization and an admissible constant initial field. | Each FE output, each blend and the final output equal the initial constant array. | `eulerSsprk2Stages_constant`, `eulerSsprk3Stages_constant`. |
| U-S4 | Mesh, Time, Gas and Regularization. The means of the particular FE input under consideration are admissible. | At that FE evaluation every face receives two admissible traces. First order uses the current means, MUSCL uses the paired fallback, and WENO uses the accepted E-A fallback. | `eulerSsprk2Stage_tracesAdmissible`, `eulerSsprk3Stage_tracesAdmissible`. |
| U-B1 | Mesh, Time and Regularization, for the three proposed Burgers compositions. | Each executable SSP result represents its corresponding periodic mathematical operator in length and at each index. | `burgersNonuniformSsprk2_refines`, `burgersNonuniformSsprk3_refines`, `burgersWenoSsprk2_refines`. |
| U-B2 | Mesh, Time and Regularization over the reals, for the same three compositions. | Every FE output, blend and final output retains the initial scalar weighted total. | `burgersNonuniformSsprk2Stages_weightedTotal`, `burgersNonuniformSsprk3Stages_weightedTotal`, `burgersWenoSsprk2Stages_weightedTotal`. |
| U-B3 | Mesh, Time, Regularization and a constant real initial field, for the same three compositions. | Every FE output, blend and final output equals the initial constant array. | `burgersNonuniformSsprk2Stages_constant`, `burgersNonuniformSsprk3Stages_constant`, `burgersWenoSsprk2Stages_constant`. |
| U-I | Any well-typed selectors and kernel arguments in the common arithmetic backend, for either model. | The unified entry point equals the specific step in the dispatch table for every reconstruction, integrator and mesh. Prove an equation for each selector case by reduction or a dispatch lemma. | `CFDLean.Exec.FV1D.burgersStep_dispatch` and `CFDLean.Exec.FV1D.eulerStep_dispatch`, for `burgersStep` and `eulerStep`. |

For U-L6 and U-S2 conservation uses the same face value in two adjacent updates. The real operations
in the kernels are total. These statements require neither admissible means nor the refinement hypotheses.
The coverage matrix is informative. U-I is the dispatch obligation that transfers each matrix entry's
refinement to the unified call under that refinement's own hypotheses.

## Type stability and shared interface

Preserve [the pinned types](../evidence/raw-types.json) and all accepted declarations. In particular,
[`CFDLean.Exec.FV1D.EulerReconstruction`](../CFDLean/Exec/EulerReconstruction.lean) retains its original
`.minmod` and `.weno` constructors. Define the new targets alongside the accepted declarations.

In `CFDLean.Exec.FV1D`, propose shared `ReconstructionOption` cases `.firstOrder`, `.muscl L` and
`.wenoJS5 ε`; shared `TimeIntegrator` cases `.forwardEuler`, `.ssprk2` and `.ssprk3`; and shared
`MeshOption` cases `.uniform dx` and `.explicit widths`. Both entry points take these same selectors,
the prescribed `dt` and the model's cell array. The Euler entry point also takes the Euler gas and arithmetic
arguments needed to build the model and apply the validity test. When a route takes a width array, the implicit
route passes `Array.replicate U.size dx`. An explicit route passes the supplied array even when its entries all
happen to be equal. Driver flags, parsing and timestepping policy are planned for PR-U1a.

In the dispatch table, targets prefixed `FV1D.` are in `CFDLean.Exec.FV1D`. The other Burgers targets
are in `CFDLean.Exec`, and the other Euler targets are in `CFDLean.Exec.FV1D` or are the accepted call
notation above. Each target receives the same `dt`, data and relevant model and reconstruction parameters.
The implicit first-order Burgers routes use the E0 array family for all three integrators. The FVA-B
binding records the shared FV1D one-step operator for the same exact-real first-order scheme.

| Model | Reconstruction | Integrator | Implicit uniform target | Explicit-width target |
|---|---|---|---|---|
| Burgers | First order | FE | `eulerStepArray` | `FV1D.nonuniformStepArray FV1D.burgers` |
| Burgers | First order | SSPRK2 | `ssprk2StepArray` | `burgersNonuniformSsprk2` |
| Burgers | First order | SSPRK3 | `ssprk3StepArray` | `burgersNonuniformSsprk3` |
| Burgers | MUSCL, each `L` | FE | `limiterEulerStepArray L` | `nuLimiterEulerStepArray L` |
| Burgers | MUSCL, each `L` | SSPRK2 | `limiterSsprk2StepArray L` | `nuLimiterSsprk2StepArray L` |
| Burgers | MUSCL, each `L` | SSPRK3 | `limiterSsprk3StepArray L` | `nuLimiterSsprk3StepArray L` |
| Burgers | WENO-JS5 | FE | `burgersWenoStep` | `burgersWenoStep` |
| Burgers | WENO-JS5 | SSPRK2 | `burgersWenoSsprk2` | `burgersWenoSsprk2` |
| Burgers | WENO-JS5 | SSPRK3 | `burgersWenoSsprk3` | `burgersWenoSsprk3` |
| Euler | First order | FE | `stepArray` with Euler model | `nonuniformStepArray` with Euler model |
| Euler | MUSCL minmod | FE | `acceptedEulerReconstructedFE(.minmod)` | `acceptedEulerReconstructedFE(.minmod)` |
| Euler | MUSCL, each other `L` | FE | `eulerMusclStep L` | `eulerMusclStep L` |
| Euler | WENO-JS5 | FE | `acceptedEulerReconstructedFE(.weno)` | `acceptedEulerReconstructedFE(.weno)` |
| Euler | Each reconstruction | SSPRK2 | `eulerSsprk2Step` | `eulerSsprk2Step` |
| Euler | Each reconstruction | SSPRK3 | `eulerSsprk3Step` | `eulerSsprk3Step` |

The [draft result map](FV1D-unified-results.json) records the obligations and their control. It is ready
for independent contract review with empty declaration bindings.

## Exact controls

Run [the independent Fraction oracle](../benchmarks/ReviewCases/fv1d_unified_oracle.py) with
`python3 benchmarks/ReviewCases/fv1d_unified_oracle.py`. Indices in the output start at zero. Each step prints
the means and weighted totals at every FE evaluation and Shu–Osher blend. The following checkpoints give
rational expected outputs.

| Control | Inputs | Expected output |
|---|---|---|
| Physical contact (U-L2, U-L6, U-S1, U-S2, U-I) | Widths `(320/121, 105/169, 320/121, 105/169)`, `γ=2`, `dt=53760/173641`. Densities `(64/169, 441/121, 64/169, 441/121)`, `m=0`, `E=1/2`. FE and both SSP schemes for first order and every limiter. | All totals `(133570/20449, 0, 66785/20449)`. `Y1=Z2` has density 1 throughout. SSPRK2 ends with alternating densities `(233/338, 281/121)`. SSPRK3 uses alternating `Y2` densities `(361/676, 361/121)` and ends with `(4777/6422, 14417/6897)`. Momentum and energy stay `0` and `1/2`. All stages avoid fallback. |
| Smooth fixed-speed sweep (U-L1, U-L6, U-S2) | Widths `(1, 3/2, 1, 1/2)`, densities `(1, 5/4, 1, 3/4)`, `m=0`, `E=1`, `γ=2`, `dt=1/32`, prescribed face dissipation speed 2. First order and all six limiters with FE and both SSP schemes. | All totals `(17/4, 0, 4)`. Cell 1 density after the first FE evaluation in method order first, none, minmod, mc, superbee, vanleer, vanalbada is `(119/96, 1793/1440, 199/160, 1793/1440, 359/288, 239/192, 677/544)`. All stages avoid fallback. |
| Fallback through SSPRK3 (U-L4, U-S4) | Widths `(1, 1, 1, 2)`, means `((1,−3,5),(1,−2,3),(1,−1,3),(1,−1,3))`, `γ=2`, `dt=1/1024`, prescribed dissipation speed 5 and minmod. | Fallback at cell 1 in each of the three FE evaluations. Totals `(5, −8, 17)` throughout. `Y1[1]=(1023/1024,−2045/1024,6143/2048)`. |
| Pinned minmod trace (U-L1, U-L3, U-L4) | Unit widths on the first three means of the fallback control, `γ=2`, owner 1. See [FVT lines 11–20](../benchmarks/ReviewCases/EulerTraces.lean#L11-L20) and [reconstructed Euler lines 9–18](../benchmarks/ReviewCases/EulerReconstructedStep.lean#L9-L18). | Raw pressures `(−1/8, 15/8)`. Selected pair `((1,−2,3),(1,−2,3))`. |
| Constant Euler (U-L5, U-S3, U-I) | Uniform unit widths and explicit widths `(1, 3/2, 1, 1/2)`, every mean `(7,7,16)`, `γ=7/5`, `dt=1/16`, `ε=1`. Both SSP schemes for first order, all limiters and WENO. | Every stage equals the initial field, with totals `(28,28,64)` on each mesh and no fallback. |
| Scalar first order and WENO (U-B1, U-B2, U-I) | Widths `(1, 3/2, 1, 1/2)` and unit widths, data `(0,1/4,0,−1/4)`, `dt=1/16`, `ε=1`. First-order SSPRK2/3 and WENO SSPRK2. | Weighted totals `1/4` and `0`, respectively, at every stage. For graded first-order SSPRK2 the final cell 0 is `47/2359296`. For uniform WENO SSPRK2, `Y1[1]=13101135240449/52528384210400` and cells 1 and 3 of the final field are exact negatives of one another. The oracle prints all final fractions on both meshes. |
| Constant Burgers (U-B3, U-I) | Unit widths and explicit widths `(1, 3/2, 1, 1/2)`, means `(1/4, 1/4, 1/4, 1/4)`, `dt=1/16`, `ε=1`. First-order SSPRK2/3 and WENO SSPRK2. | Every stage equals the initial field and the weighted total is 1 on each mesh. |

The oracle gives numerical checkpoints for representative U-I routes. The dispatch equations themselves bind the unified executable entry points.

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
