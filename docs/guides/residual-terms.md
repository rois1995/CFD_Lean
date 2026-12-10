# Add diffusion or a source

Start from the [scalar advection–diffusion contract](../../specifications/CONTRACTS-C4-proposal.md) for the C4 scope and planned acceptance examples. The [shared kernel](../../CFDLean/Exec/FV/Kernel.lean) separates the integrated residual in `SemiDiscrete` from inverse mass and advances with `advanceFE`.

## Add a diffusive term

Define one oriented, integrated transfer per face. Specify how the gradient or jump, coefficient, face measure and boundary data enter the transfer. Prove the signed interior contributions cancel and identify the remaining boundary term. Add the term to the convective residual before inverse mass for an unsplit method. Exercise a nonconstant periodic profile and, for a tagged domain, a face with prescribed diffusive flux.

## Add a source term

Define the integrated cell contribution with its sign, units, spatial data and stage time. A volumetric production term enters the residual with a minus sign under the `advanceFE` convention. Prove its contribution to the volume-weighted balance. Exercise zero source and a source with a known integrated production, including stage times if the source varies in time.

## Compose the step and qualify execution

Prove the timestep condition and any invariant for the actual combined residual, or prove the individual substeps and their composition for a split method. A control that passes a single-term restriction but fails the joint restriction can distinguish the two. Bind execution through the shared operator and run a paired exact-reference case. For a machine claim, qualify the operation order, coefficient representation and observed stages for the chosen backend. See [composable guarantees](../concepts/composable-guarantees.md).
