# Add diffusion or a source

Start from the [scalar advection–diffusion contract](../../specifications/CONTRACTS-C4-proposal.md) for the C4 hypotheses and acceptance examples. The [shared kernel](../../CFDLean/Exec/FV/Kernel.lean) separates the integrated residual in `SemiDiscrete` from inverse mass and advances with `advanceFE`.

## Add a diffusive term

Define one oriented, integrated transfer per face. Specify how the gradient or jump, coefficient, face measure and boundary data enter the transfer. Prove the signed interior contributions cancel and identify the remaining boundary term. Add the term to the convective residual before inverse mass for an unsplit method. Exercise a nonconstant periodic profile and, for a tagged domain, a face with prescribed diffusive flux.

## Add a source term

Define the integrated cell contribution with its sign, units, spatial data and stage time. A volumetric production term enters the residual with a minus sign under the `advanceFE` convention. Prove its contribution to the volume-weighted balance. Exercise zero source and a source with a known integrated production, including stage times if the source varies in time.

## Compose the step and qualify execution

Prove the timestep condition and any invariant for the actual combined residual, or prove the individual substeps and their composition for a split method. A control that passes a single-term restriction but fails the joint restriction can distinguish the two. Bind execution through the shared operator and run a paired exact-reference case. For a machine claim, qualify the operation order, coefficient representation and observed stages for the chosen backend. See [composable guarantees](../concepts/composable-guarantees.md).

## Worked case with periodic advection, diffusion and a source

The [advection–diffusion instance](../../CFDLean/Exec/FV/Instances/AdvectionDiffusion.lean)
combines the upwind and diffusive transfers in one residual. The
[residual and balance proof](../../CFDLean/Exec/FV/Contracts/C4Residual.lean)
binds the shared step and the volume-weighted source law. The
[joint CFL proof](../../CFDLean/Exec/FV/Contracts/C4CFL.lean) bounds the
update when the sum of the advection and diffusion CFL numbers is at most one.

With cell width \(1/2\), velocity \(1/2\), diffusivity \(1/8\) and timestep
\(1/2\), the pulse \((1,0,0)\) evolves to \((0,3/4,1/4)\). Adding source
\((1/2,-1/4,0)\) gives \((1/4,5/8,1/4)\) and raises the weighted amount by
\(1/16\). At timestep \(3/4\), the individual CFL numbers are both \(3/4\).
Their sum is \(3/2\), and the pulse evolves to \((-1/2,9/8,3/8)\). The
joint condition therefore governs the invariant interval for the combined step.

Integration CI evaluates the [Lean fixture](../../benchmarks/ReviewCases/C4Fixture.lean)
through the rational shared operator and compares the output with the
[independent fraction oracle](../../benchmarks/ReviewCases/c4_periodic_transport_oracle.py).
The result bindings record the guarantees of the exact-real periodic Forward Euler step.
