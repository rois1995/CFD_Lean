# Executable Burgers kernels

| Milestone | Computable kernel | Exact-real refinement |
|---|---|---|
| [E0](../../references/Burgers-E0.md) | [Kernel](Kernel.lean), first-order Rusanov | [Refinement](Refinement.lean) |
| [E0b](../../references/Burgers-E0b.md) | [MusclKernel](MusclKernel.lean), minmod MUSCL | [MusclRefinement](MusclRefinement.lean) |
| [E0c](../../references/Burgers-E0c.md) | [LimiterKernel](LimiterKernel.lean), selectable MUSCL limiter | [LimiterRefinement](LimiterRefinement.lean) |
| [FVNA](../../references/FV1D-nonuniform-array.md) | [NonuniformKernel](NonuniformKernel.lean), one width per cell: first order and MUSCL with a limiter | [NonuniformRefinement](NonuniformRefinement.lean), [NonuniformTransfer](NonuniformTransfer.lean) |
| [FV1D-U U1L-1](../../references/FV1D-unified.md) | [UnifiedMUSCL](UnifiedMUSCL.lean), Euler MUSCL and Burgers SSP | [Euler MUSCL](UnifiedMUSCLRefinement.lean), [Burgers SSP](UnifiedBurgersRefinement.lean). Independently accepted. |
| [FV1D-U U1L-2](../../references/FV1D-unified.md) | [FV1DUnifiedSSP](FV1DUnifiedSSP.lean), shared selectors and dispatch, Euler SSPRK2/3 | [Euler SSP refinement and stage invariants](FV1DUnifiedSSPRefinement.lean). [Independently accepted](../../reviews/FV1D-U/Acceptance.md). |

[RealScalar](RealScalar.lean) and [RealScalarSign](RealScalarSign.lean) instantiate the arithmetic interfaces over `ℝ`.
The refinement proofs connect arrays using those instances to the periodic schemes and transfer the stated guarantees.
The kernel is arithmetic-polymorphic through `Scalar α`. The native driver selects `Float` (binary64) and handles
initialization, parsing and diagnostics. Its arithmetic and output are outside the exact-real proof boundary.
[Driver](../../FVMain.lean) · [E1 backend contract](../../roadmap/NEXT.md#priority-2---e1-machine-arithmetic-strategy)

FVNA reuses the first-order FVA kernel [FV1D](FV1D.lean) for Burgers and Euler. Its exact real controls are in
[NonuniformControls](NonuniformControls.lean). [NonuniformKernelSmoke](NonuniformKernelSmoke.lean) runs the non-uniform
kernels in `Float` on the control data with `#eval`; it prints the outputs and proves nothing (`Float` error bounds
belong to E1).

## Model-selecting driver

```bash
lake exe fv1d --case cases/burgers-sine.json
lake exe fv1d --case cases/burgers-sine-minmod.json --dump
lake exe fv1d --case cases/euler-density-wave.json --cells 80 --dump
```

Burgers and Euler cases share first order, six MUSCL limiter choices, WENO-JS5, and the FE, SSPRK2 and SSPRK3
integrators. Select the reconstruction, mesh, initialization, integrator and time policy in the case. Set
`time.steps` to zero with the fixed policy and use `--dump` to inspect the initial state. Euler dump rows contain
density, x-momentum density and total energy density in that order.
[Case-file guide and CLI overrides](../../docs/guides/case-files.md) ·
[Time settings](../../docs/guides/time-integrator.md#choose-a-timestep-in-fv1d) ·
[Driver amendment 3](../../specifications/FV1D-driver-amendment-3.md) ·
[Saved diagnostics and references](../../docs/guides/run-output.md)

WENO-JS5 uses regularization `1e-6` and wraps the stencil when it contains fewer than five distinct cells.
Euler WENO uses separate nonlinear weights for each conserved variable. If either Euler reconstructed endpoint has
nonfinite components or nonpositive density or pressure, both endpoints of that cell revert to its mean.
The driver also checks admissibility at the FE stage inputs and after each whole step.

Unified updates call `burgersStep` or `eulerStep`. For stage checks the driver evaluates
the intermediate FE inputs with the same operators and coefficients, then calls the
whole-step dispatch. SSPRK2 repeats one FE evaluation and SSPRK3 repeats two. Uniform
Burgers WENO stage replay reuses the initial step's replicated width array, as its
accepted SSP kernel does. A [driver proof](../../FV1DDriverStages.lean) equates each
stage composition with the corresponding dispatch, and a native replay compares all
96 cases bitwise.

Each unified manifest records the matching exact-real result IDs and `U-I`. The table
groups identical entries from the [frozen coverage table](../../specifications/FV1D-unified-proposal.md).
See the [FV1D-U proof map](../../references/FV1D-unified.md) for the claim hypotheses and
the [timestep guide](../../docs/guides/time-integrator.md) for driver behavior.

| Model and reconstruction | Integrator | Implicit uniform | Explicit widths |
| --- | --- | --- | --- |
| Burgers first order | FE | FVA-B, E0-S | FVNA-F |
| Burgers first order | SSPRK2/3 | E0-S | U-B1 |
| Burgers MUSCL, all limiters | All | E0c-S | FVNA-M |
| Burgers WENO-JS5 | FE | B-F, G-P | B-F |
| Burgers WENO-JS5 | SSPRK2 | U-B1 | U-B1 |
| Burgers WENO-JS5 | SSPRK3 | B-3, G-P | B-3 |
| Euler first order | FE | FVA-E | FVNA-F |
| Euler MUSCL minmod | FE | E-F | E-F |
| Euler MUSCL, other limiters | FE | U-L2 | U-L2 |
| Euler WENO-JS5 | FE | E-F, G-P | E-F |
| Euler first order, minmod or WENO-JS5 | SSPRK2/3 | U-S1 | U-S1 |
| Euler MUSCL, other limiters | SSPRK2/3 | U-L2, U-S1 | U-L2, U-S1 |


## Periodic 2D driver

```sh
lake exe fv2d --case cases/advection2d-sine-cosine-sheared-bj.json --cells 32 --dump
```

Version 2 case files select the advection velocity, periodic parallelogram mesh, scalar field, first-order or MUSCL
reconstruction and time policy. The driver uses the accepted [periodic mesh generator](PeriodicMesh2D.lean) and
[Forward Euler and SSP kernels](PeriodicMUSCL.lean). [2D case guide](../../docs/guides/case-files.md#periodic-2d-schema-version-2) ·
[Driver amendment](../../specifications/MD-muscl-exec-driver-amendment-1.md)


## Indexed 2D driver

```sh
lake exe fv2d --case cases/fixed-euler-triangles.json --dump
```

The scalar and Euler triangle and patch cases supply ordered [fixed-mesh records](FixedMesh.lean) and reproduce the
one-step regression controls. [Indexed case guide](../../docs/guides/case-files.md#indexed-2d-schema-version-2) ·
[Driver amendment](../../specifications/MD-fixed-mesh-driver-amendment-1.md)
