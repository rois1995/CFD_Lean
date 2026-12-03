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

From the repository root, run the first-order scheme or select a MUSCL limiter.

```bash
lake exe fv1d --model burgers 200 200 0.4
lake exe fv1d --model burgers 200 600 0.12 --limiter vanleer
```

The positional arguments select cell count, steps and CFL number. Limiter names are `none`, `minmod`, `mc`, `superbee`,
`vanleer` and `vanalbada`. `--muscl` alone is equivalent to `--limiter none`. This unlimited scheme can overshoot.
Use `--limiter minmod` to run the E0b scheme. Add `--dump` to print the final cell values after the diagnostics.

## Model-selecting driver

```bash
lake exe fv1d --model burgers 200 600 0.12 --limiter vanleer
lake exe fv1d --model burgers 48 12 .12 --weno --dump
lake exe fv1d --model burgers 4 3 .12 --widths .1,.2,.3,.4 --muscl --dump
lake exe fv1d --model euler 4 --dump
lake exe fv1d --model euler 4 --widths .1,.2,.3,.4 --dump
```

Burgers defaults to 200 cells, 200 SSPRK3 steps and CFL 0.4. Uniform runs sample the midpoint sinusoid
and report integral drift, extrema and periodic total variation.

Both models default to uniform spacing on the periodic unit interval. To supply a mesh, give
`--widths` followed by a comma-separated list in increasing cell order from the left boundary.
Supply one finite, strictly positive decimal per cell. The widths must sum to one within
an absolute tolerance of `1e-12`. With explicit widths Burgers samples the sinusoid at each
cell midpoint, uses the smallest width for its fixed timestep and reports width-weighted integrals.

Euler runs the [periodic density wave](../../benchmarks/fv1d/README.md) with four cells by default.
It initializes each cell with its analytic mean and advances with Rusanov fluxes and Forward Euler.
The default uses first-order face states.
Each step uses CFL 0.4, the smallest width and the current maximum endpoint speed. First order uses the cell means. MUSCL and WENO use the
selected states at the very faces passed to Rusanov, after any paired fallback. The last step ends at
`t = 1/8`. Output gives initial and final integrals and the width-weighted L1 errors against the translated
analytic cell means. Each dump row gives density, x-momentum density and total energy density in that order.
The driver checks density and pressure after each step. These are binary64 measurements.

Burgers accepts `--weno` on either mesh. Each SSPRK3 stage reconstructs both periodic traces from
the cell widths using scalar WENO-JS5 with regularization `1e-6`, then evaluates one Rusanov flux per face.


Legacy Euler accepts `--muscl` (componentwise minmod) or `--weno` on either mesh, for example
`lake exe fv1d --model euler 6 --widths .1,.15,.2,.25,.2,.1 --weno --dump`.
WENO uses separate nonlinear weights for density, momentum and total energy. If either reconstructed
endpoint has nonfinite components or nonpositive density or pressure, both endpoints of that cell revert
to its mean. The driver checks the updated means after each Forward Euler step. The runtime check and
the face fallback establish no general positivity theorem for time stepping.

For fewer than five distinct cells WENO wraps and reuses periodic entries. This defines a repeated-stencil
update, including the singleton case, without a distinct-stencil fifth-order accuracy claim.


## Unified `fv1d` driver

Burgers and Euler accept the same eight reconstruction choices (first order, six MUSCL
limiters and WENO-JS5), three integrators (FE, SSPRK2 and SSPRK3), and two periodic mesh
choices (implicit uniform and explicit widths). Any of `--integrator`, `--cfl`,
`--timestep`, `--final-time` or `--steps` selects the unified interface. Invocations
using the legacy positional interface keep their existing numerics and output.
Bare `--muscl` selects the unlimited limiter in unified mode for both models.
Use `--limiter NAME` with or without `--muscl` to select that limiter explicitly.
Legacy Euler `--muscl` uses minmod until the legacy CLI is retired after PR-B.
`--cfl` and `--final-time` are correctly rounded, and a run takes at most 10^9 steps.

`fv1d --case FILE [--cells N] [--dump]` runs a [case file](../../docs/guides/case-files.md) through the same unified
path: the case sets the initial condition, mesh grading, scheme, time settings and γ, and may give an exact solution
for `reference.csv` and L1 errors. Uniform grading keeps the implicit uniform mesh and the E1/E1S eligibility.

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
