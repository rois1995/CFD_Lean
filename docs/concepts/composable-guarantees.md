# Composable guarantees

A finite-volume execution path picks a physical model, mesh and boundary rule, reconstruction, numerical transfer and time integrator. The [shared kernel](../../CFDLean/Exec/FV/Kernel.lean) assembles the spatial operator. The [tableau](../../CFDLean/Exec/FV/Tableau.lean) supplies the stages and blends. Guarantees follow from the witnesses for those blocks and the hypotheses of the theorem that combines them.

| Level | What the evidence establishes |
| --- | --- |
| Exact-real theorem | If the stated premises hold for the selected blocks, the assembled real step has the stated property. Premises can include positive cell volumes, admissibility, a reconstruction identity and CFL bounds at individual stages. |
| Qualified machine method | The chosen checker or bound has a soundness theorem for this configuration and arithmetic backend. It specifies what observations and premises are required. |
| Issued run certificate | For the recorded inputs and observations, the evidence gives the certified norm, bound and covered prefixes. The manifest also identifies unavailable methods or checker rejections. |

An exact-real refinement identifies the discrete reference for a run. A machine certificate bounds error against that reference under its stated assumptions. Discretization error relative to a PDE solution requires a separate result.

## Follow one composed path

For periodic first-order Burgers with Rusanov and Forward Euler, periodic face accounting gives conservation, and the [Burgers contract](../../CFDLean/Exec/FV/Contracts/Burgers.lean) supplies an invariant interval under its domain and CFL premises. Replacing Forward Euler with SSPRK3 lets the [SSP theorem](../../CFDLean/Exec/FV/Contracts/SSP.lean) reuse the FE result when the FE premises hold at each stage and the blends preserve the convex domain.

A periodic uniform first-order Burgers path can use a qualified [shadow checker](../../specifications/CONTRACTS-C2m-proposal.md#claims-and-hypotheses) when the selected integrator and run meet its requirements. Switching to MUSCL changes the traces supplied to the flux. Periodic balance still follows from the shared face accounting where its hypotheses hold, while the first-order shadow method becomes unavailable. An eligible MUSCL dyadic run needs its own evidence for the selected limiter and observations. A recorded stage check or accepted prefix applies to the actual case and method that produced it.

The three certification methods use different evidence. A priori analysis applies a bound once its premises are checked. Dyadic interval checking encloses operations and checks the applicable branch or domain conditions. Shadow checking propagates verified local defects around supplied centres and accounts for the distance from the saved machine values to those centres. See the [common reference and method contracts](../../specifications/CONTRACTS-proposal.md#52-three-methods-one-exact-reference) and [run output guide](../guides/run-output.md).

For implicit uniform first-order Burgers, the a priori path selects a
method-specific checker and executable qualification for Forward Euler or
SSPRK3. The SSP composition theorem connects the exact-real stages, and the
SSPRK3 machine certificate additionally accounts for the compiled blend
coefficients and rounding at each stage. See the [native eligibility and run evidence](../guides/run-output.md#a-priori-evidence-for-first-order-burgers).

## Where each substitution is checked

The [extension criteria](../../specifications/CONTRACTS-proposal.md#53-extension-acceptance-across-block-types) pair a compatible substitution with a control. The rational fixtures exercise the assembled polynomial, rational and branch operations. The linked real theorems state the premises under which their properties hold for an arbitrary state.

| Block | Lean fixture and control | Exact-real obligation |
| --- | --- | --- |
| Limiter | Keep periodic Burgers, MUSCL and FE fixed. Minmod and van Leer give different rational updates on unequal same-sign slopes. [Limiter and reconstruction fixtures](../../CFDLean/Verification/ContractsC1bTVD.lean) | Inherit the scalar interval and TVD results from the selected limiter's slope bound, positive width and the corresponding CFL. On a uniform grid, minmod has slope constant θ = 1 and van Leer has θ = 2. The sufficient CFL coefficient changes from 6 to 8. [Limiter slope witnesses](../../CFDLean/Exec/LimiterRefinement.lean) · [Uniform and graded MUSCL contracts](../../CFDLean/Exec/FV/Contracts/BurgersMinmodTVD.lean) |
| Reconstruction | Replace first-order Burgers traces with MUSCL/minmod using the same mesh, transfer and FE step. Both conserve the total at the qualifying step. Increasing the timestep makes the reconstructed result leave the input interval. [Reconstruction fixtures](../../CFDLean/Verification/ContractsC1bTVD.lean) · [Euler trace selection and fallback](../../CFDLean/Verification/ContractsC1bTraces.lean) | Periodic face accounting gives balance. The reconstructed invariant-domain proof additionally uses the selected trace mean identity and admissible half-cell updates. [Periodic balance](../../CFDLean/Exec/FV/Contracts/PeriodicBindings.lean) · [Reconstructed update](../../CFDLean/Exec/FV/Contracts/ReconstructedUpdate.lean) |
| Equation and model | Run the periodic two-dimensional assembly with advection and Burgers, and exercise Euler FE on its three-component field. The model/flux control rejects a scalar advection transfer where the Euler type is required. [Scalar model fixtures](../../CFDLean/Verification/ContractsGeometryPeriodic.lean) · [Euler FE fixture](../../CFDLean/Verification/ContractsC1Euler.lean) · [Type control](../../CFDLean/Verification/ContractsMultiBlock.lean) | The mesh balance is shared. Euler strict admissibility uses the model's density, pressure and endpoint-speed premises. [Periodic 2D balance](../../CFDLean/Exec/FV/Contracts/Periodic2DBalance.lean) · [Euler contract](../../CFDLean/Exec/FV/Contracts/Euler.lean) |
| Numerical flux | Swap upwind for Rusanov on the same advection field. Check orientation and equal-trace consistency. A larger timestep preserves the upwind interval but makes the Rusanov output negative. [Flux fixture](../../CFDLean/Verification/ContractsFluxControl.lean) | Balance uses the same oriented transfer on the two incidences of an interior face. An interval proof needs the selected transfer's speed and CFL witness. [Periodic balance](../../CFDLean/Exec/FV/Contracts/PeriodicBindings.lean) · [Rusanov obligations](../../CFDLean/Exec/FV/Contracts/Rusanov.lean) |
| Mesh and boundary | Compare uniform and graded Burgers and exercise an indexed advection boundary. Changing the exterior inflow changes the balance. Reversing one normal breaks metric closure and constant preservation. [Uniform and graded fixtures](../../CFDLean/Verification/ContractsC1bTVD.lean) · [Indexed boundary fixture](../../CFDLean/Verification/ContractsGeometry.lean) | The weighted amount includes the signed physical boundary transfer. Constant preservation requires metric closure and matching constant exterior traces. [Indexed balance](../../CFDLean/Exec/FV/Contracts/IndexedBalance.lean) · [Boundary obligations](../../CFDLean/Exec/FV/Contracts/IndexedBoundary.lean) |
| Time discretization | Change FE to SSPRK2 and SSPRK3 over the same spatial operator. The compiled run control accepts FE and stops both SSP methods at stage 2 under the same CFL limit. [Lean SSP fixture](../../CFDLean/Verification/ContractsC1SSP.lean) · [Driver replay](../../benchmarks/ReviewCases/contracts_multi_block_replay.py) | SSP inherits invariant domains from FE under the premises at each stage and closure of the domain under convex blends. [SSP theorem](../../CFDLean/Exec/FV/Contracts/SSP.lean) |
| Residual terms | Add diffusion and a source to periodic advection. The rational oracle checks the residual and amount, including a timestep that passes the separate restrictions and fails the joint restriction. [C4 fixture](../../benchmarks/ReviewCases/C4Fixture.lean) · [Independent oracle](../../benchmarks/ReviewCases/c4_periodic_transport_oracle.py) | Diffusion enters the oriented face transfer and the source enters the cell term. The joint interval theorem uses the combined CFL and a source-compatible domain. [Residual and balance](../../CFDLean/Exec/FV/Contracts/C4Residual.lean) · [Joint CFL](../../CFDLean/Exec/FV/Contracts/C4CFL.lean) |

The combined replay switches periodic Burgers to MUSCL, van Leer and SSPRK3. An independent rational oracle checks weighted conservation and the binary64 componentwise error at the saved prefix. The MUSCL dyadic checker supplies the bound. The manifest reports first-order dyadic and shadow methods as unavailable for this reconstruction and reports that the a priori trajectory bound is unavailable for this path. [Lean fixture](../../CFDLean/Verification/ContractsMultiBlock.lean) · [Manifest replay](../../benchmarks/ReviewCases/contracts_multi_block_replay.py)

The [retirement audit](../../reviews/CONTRACTS/C3-Closure-Audit.md) traces the old finite-volume inventory to its shared successors, pinned archives and compiled checks.

## Contributor guides by block

Choose the shared extension point in the [block extension guide](../guides/block-extensions.md) before following the guide for that block.

| To add | Guide |
| --- | --- |
| An equation or physical model | [Physics model](../guides/physics-model.md) |
| A mesh, space or stencil view | [Mesh and geometry](../guides/geometry.md) |
| A rule for exterior traces | [Boundary rule](../guides/boundary-rule.md) |
| A trace reconstruction or a limiter | [Reconstruction](../guides/reconstruction.md) · [Limiter](../guides/limiter.md) |
| A numerical flux | [Numerical flux](../guides/numerical-flux.md) |
| A time discretization | [Time integrator](../guides/time-integrator.md) |
| A diffusive term or source | [Diffusion and sources](../guides/residual-terms.md) |
| An execution representation or backend | [Executable kernel](../guides/executable-kernel.md) |
| A proof or machine certificate | [Proof certificate](../guides/proof-certificate.md) |
| A versioned run manifest or payload | [Manifest schema](../guides/manifest-schema.md) |
