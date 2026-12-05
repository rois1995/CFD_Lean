# KERNEL-UNIFY U1 · Shared finite-volume layers and 1D instances

**Decision requested.** Independently freeze the 1D implementation contract at the reviewed proposal head.
Exercise the [U0 architecture](KERNEL-UNIFY-proposal.md) with periodic 1D meshes, Burgers, Euler and scalar
advection. Freeze the byte-replay baseline on `develop` at `ab7976a057b94e028db196fe02139593192d35e3`. The [result map](KERNEL-UNIFY-U1-results.json) reserves the IDs below.

## Principles compliance

- Apply [Principles §§3–5](../roadmap/PRINCIPLES.md#3-be-discretization-agnostic-at-the-right-level) and
  [Sequencing §§3–5](../roadmap/SEQUENCING.md#3-non-uniform-fixed-1d-finite-volume). The runtime mesh supplies
  oriented faces and measures, and a cell-mean space supplies DoFs. An implicit uniform mesh and an explicit
  width mesh instantiate the same typed API. The spatial method sees the mesh and stencil without inspecting
  model names. Compile the 2D-facing mesh, space, face iteration, oriented area and dependent run state signatures.
- Apply [Principles §§6–10](../roadmap/PRINCIPLES.md#6-physical-boundary-conditions-and-discrete-boundary-realizations-are-different-layers)
  and [Sequencing §§7–8](../roadmap/SEQUENCING.md#7-positivity--admissibility-framework). Seam faces have two
  incidences. Use scalar MUSCL and WENO, component lift, model admissibility, ordered transfer and shared residual
  and time composition. Keep the two legacy 1D gather/update expressions within the U0 profiles. On equal-width
  explicit meshes, preserve the explicit-width formula wherever the old selector uses it.
- Apply [Principles §§11, 16–18](../roadmap/PRINCIPLES.md#11-exact-real-floating-point-and-optimized-results-are-different-claims)
  and [Sequencing §§10, 13 and 17](../roadmap/SEQUENCING.md#10-variable-timestep--cfl-policy). Separate exact-real
  laws, executable compatibility and backend certificates. Drivers choose timesteps and observe the shared
  schedule. Keep the existing backend capabilities, and test the extension boundary with a genuine third model.

## Claims and hypotheses

| ID | Required implementation result |
| --- | --- |
| KU1-L | The six U0 layers run through one 1D cell-centered FV path. Provide the compiled runtime mesh/space and semi-discrete interfaces, instance inputs, and one monadic tableau interpreter for FE, SSPRK2 and SSPRK3. Scalar MUSCL and WENO-JS5 use stencil data and the existing scalar formulas. Reuse the comparison-free minmod under `Scalar` alone. Euler uses a finite component view and the model-supplied paired fallback on stage-local traces. |
| KU1-G | Over ℝ, prove signed cancellation and volume-weighted amount conservation for closed periodic incidence with positive volumes. Prove constant preservation under geometric closure, constant-preserving reconstruction, consistent transfer and the model's compatible admissibility rule. Prove relabeling under an equivalence carrying incidence, measures and stencils, and one indexed-to-real refinement under the component, geometry, reconstruction and flux correspondence premises. Transfer conserved linear amounts and fixed points through the shared SSP compositions. |
| KU1-E | Prove equality at the original arithmetic assumptions and original valid input domain for each legacy surface in the crosswalk. Keep operation order, observer order, and the same first failing check. Existing signatures with total array behavior keep their accepted behavior on empty and short inputs and on mismatched width arrays where applicable. Use the original `widthAt` default or a compatibility witness for the affected surface. Geometry theorems use their original positive measures, width alignment and WENO regularization hypotheses. |
| KU1-A | Add constant-velocity scalar advection through the canonical profile, with first order, the existing MUSCL options and WENO-JS5 on both mesh selectors, for FE/SSPRK2/SSPRK3. The physical flux is `a*u` in the positive unit orientation and the numerical transfer uses the existing upwind tie rule. Give the exact-real correspondence and conservation/constant corollaries. For first order over ℝ, prove maximum bounds and volume-weighted L¹ nonexpansion when `dt ≥ 0` and `dt * abs a ≤ volume i` for every cell, and lift under that premise to SSPRK2/3. The CFL premise makes the FE state a convex combination and its weighted face contributions cancel. |
| KU1-D | Route the actual `fv1d` selector, FE and stage observations through these instances. Match the baseline byte-for-byte on the legacy replay matrix and run the advection controls below. Driver time policy, native stage stops, case validation and legacy provenance remain compatible. |

Bounds and L¹ results in KU1-A are for first order. They do not assert positivity or TVD for arbitrary high-order
advection or Euler updates. Preserve Burgers TVD, bounds and contraction and Euler paired-fallback and positivity
claims at their existing hypotheses. Keep accepted Lean names, elaborated types, verifier bindings and trust pins.
U3/U5 own kernel and checker re-pins. Leave 2D execution, new flux families, characteristic limiting and
DG/FEM outside U1.

## Executable equality crosswalk

The named rows require one witness for each listed entry point. Bind the witnesses under `CFDLean.Exec.FV1D.Compatibility` with the legacy declaration's short name followed by `_eqGeneric` (for example `musclEulerStepArray_eqGeneric`). A stage witness may supply separate projections
from a single equality of the observed trace. Scalar pack/read-back is evaluation at the sole component. Vector
states use extensional equality. Periodic `Fin` and `ZMod` views are transported by the existing indexing maps.

| Surface | Legacy entry points and instance arguments |
| --- | --- |
| Uniform Burgers first order and E0b-K | `Scalar.rusanov`, `eulerStepArray`, `ssprk2StepArray`, `ssprk3StepArray`, and their iterates use uniform dx and `.uniformBurgers`. `slopeAt`, `facePlus`, `faceMinus`, `musclEulerStepArray`, `musclSsprk2StepArray`, `musclSsprk3StepArray` use the same profile with minmod and `Scalar` alone. |
| Burgers limiter and FVNA | `limSlopeAt`, `limFacePlus`, `limFaceMinus`, and the three `limiter*StepArray` operations use `.uniformBurgers` with the supplied limiter. `nuBackDiff`, `nuFwdDiff`, `nuSlopeAt`, `nuLeftState`, `nuRightState`, `nuFaceFlux` and the three `nuLimiter*StepArray` operations use explicit widths and `.gradedBurgersMUSCL`. |
| FVA, explicit first order and WENO | `FV1D.face`, `FV1D.stepArray`, `FV1D.nonuniformStepArray` and `reconstructedStep` use `.fv1d`, the supplied half and model, and either means or the supplied reconstruction callback. Bridge `burgersNonuniformSsprk2`, `burgersNonuniformSsprk3`, `wenoCell`, `burgersWenoStep`, `burgersWenoSsprk2`, and `burgersWenoSsprk3` on their original stencil, widths and epsilon. |
| Euler reconstruction and FVT | `EulerTraces.slope`, `raw`, `select` and `faceStates` use lifted uniform slopes and their real admissibility rule. Bridge `eulerComponent`, `selectEulerPair`, `eulerCell`, `eulerMusclCell`, `eulerMusclStep`, and `eulerSelectedPair` using the existing conservative component order, width-aware traces and paired fallback. First order reads the means. |
| FV1D-U and drivers | `burgersStep`, `eulerForwardEuler`, `axpby`, `eulerBlend`, `eulerSsprk2Step`, `eulerSsprk3Step`, and `eulerStep` preserve every selector branch through the instance/profile crosswalk. Bridge `FV1DDriver.stages`, `burgersStageFE`, `burgersRadius` and `eulerRadius`, including reconstructed stage speeds, earliest limiting-cell diagnostics, final state checks and failure order. Include all SSPRK3 stage/combination outputs consumed by accepted E1 callers. |

Use the accepted [B0](Burgers-B0-results.json), [B1](Burgers-B1-results.json), [B2](Burgers-B2-results.json),
[B3](Burgers-B3-results.json), [B3b](Burgers-B3b-results.json), [B4](Burgers-B4-results.json),
[E0](Burgers-E0-results.json), [E0b](Burgers-E0b-results.json), [E0c](Burgers-E0c-results.json), [FVN](FV1D-nonuniform-results.json),
[FVNA](FV1D-nonuniform-array-results.json), [FV1D](FV1D-results.json), [FVA](FV1D-array-results.json),
[FVP](FV1D-positivity-results.json), [FVT](FV1D-euler-traces-results.json),
[WENO](FV1D-WENO-reconstruction-results.json), and [FV1D-U](FV1D-unified-results.json) result IDs.
The implementation supplies the theorem bindings and verifies inherited declaration types and source pins.

## Integration and pin ordering

Land the shared kernel and equality witnesses while retaining pinned reference sources. Compare the planned
driver and case-file diff with the active verifier pins before dispatch moves. In particular,
[the E1E verifier](../scripts/verify.py) checks current `FV1DUnifiedDriver.lean`, `FV1DDriverStages.lean` and
`CaseFile/Schema.lean` against its driver baseline. The E1I-M driver baseline also records these paths.
If migration changes a currently protected file, accept the applicable U3 amendment after the equality witnesses
exist and before the dispatch change enters `develop`. The amendment explains the changed file, preserves statement
types and historical commitments, and replays the accepted checker controls. A split implementation may merge
additive kernels and witnesses first, then land the amended integration. U1 acceptance includes the generic
live dispatch and full byte replay. A protected source must keep its hash until the scoped amendment is accepted.

## Acceptance controls

- Build the frozen baseline and implementation candidate separately with the pinned [toolchain](../lean-toolchain)
  and same runner. Run every baseline `cases/burgers-*.json` and `cases/euler-*.json` with its committed defaults.
  The historical benchmark transcripts and the [benchmark Euler density-wave reference](../benchmarks/fv1d/README.md)
  are replayed through their existing harnesses. Replay the 96 selector rows in the
  [driver matrix](../scripts/test_run_output.py) and the existing WENO short-period, fixed and adaptive CFL,
  certificate, parser and stage-stop controls in the [FV1D](../scripts/test_fv1d.py) and
  [case runner](../scripts/test_case_runs.py) suites. Include explicit equal widths and a stage rejection with
  partial output. Use identical input bytes, revision override, flags, working and output paths on both binaries.
  Compare exit status, stdout, stderr, output file sets and saved bytes. Record runner, revision SHAs, binaries'
  digests and the exact invocations in hosted evidence.
- For independent advection sign controls, take periodic widths `(1/4, 1/2, 1/4)`, means `(1, 2, -1)` and
  `dt = 1/8`. At speed `1` the fluxes are `(1, 2, -1)` and the FE result is `(0, 7/4, 1/2)`.
  At speed `-1` the fluxes are `(-2, 1, -1)` and the result is `(3/2, 5/4, 0)`. Zero speed preserves all
  means. Each result has weighted amount one. Replay these in exact arithmetic and check SSP blends against
  independent rational evaluation with fresh stage traces. Through `fv1d`, check a constant solution and an
  analytic periodic translation for both signs with an independently evaluated reference, and exercise each
  mesh/reconstruction/time option. A single scalar component and one signed constant velocity suffice for the
  new case data. The proposed case uses the existing 1D schema with `model.name = "advection"`, one finite constant `model.velocity`, and scalar expression `u` for initialization and optional exact output. Exercise zero speed and a negative velocity expressly. Model-specific certificate requests are outside this instance's scope.
