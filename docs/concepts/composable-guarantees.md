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

## Contributor guides by block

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
