# Add a numerical flux

1. Place the selected flux in Schemes. Reuse the [two-point flux interface](../../CFDLean/Schemes/Scalar/NumericalFlux.lean) where it fits. Read [Rusanov](../../CFDLean/Schemes/Burgers/Rusanov.lean) for a scalar example and [Roe](../../CFDLean/Schemes/Roe/Flux.lean) for integrated Euler fluxes. Define the ordering of traces and the meaning of orientation and face measure.
2. Freeze a proposal for new scientific claims. State consistency on equal traces and the reversal identity appropriate to the transfer. Choose monotonicity, Lipschitz, entropy or positivity certificates only where model and domain assumptions justify them. Specify the relevant signal-speed and CFL conditions.
3. Prove the exact-real identities with the existing [entropy certificate interfaces](../../CFDLean/Entropy/Scalar/Certificates.lean) where applicable. Implement `NumericalTransfer` in the [shared kernel](../../CFDLean/Exec/FV/Kernel.lean) so it returns one oriented, area-integrated value per face. Select it through the applicable driver and [case-file schema](case-files.md). Reuse face traversal, signed scatter and inverse mass.
4. For an executable flux, adapt the arithmetic-polymorphic kernel and prove its real instantiation returns the specified transfer. Add equal-state, swapped-orientation, boundary/admissibility and independent reference cases. Tie any native guarantee to a backend certificate.
5. Bind the proofs in a result map, update the theorem catalog and capability evidence, and run the [local validation commands](../getting-started.md).

## Wire the transfer into the block path

Define the transfer and its signal rate from the same left and right
states and the same full oriented face area. Select them together in the
driver. Use the existing occurrence reduction for timestep planning and
the guard at each executed Forward Euler input. Reuse the same selected
traces for the rate and the flux, including the exterior trace on a
boundary face.

For an invariant-domain claim, provide a
[`FluxContract`](../../CFDLean/Exec/FV/Contracts/Blocks/Interfaces.lean)
with the nonnegative rate and both owner and neighbour decompositions.
Compose it with the matching model, mesh, boundary and tableau contracts
described in the [block extension guide](block-extensions.md). For
a reconstructed path, use the same [face quadrature and partition](../../CFDLean/Exec/FV/Contracts/Blocks/HO/Interfaces.lean)
that the transfer evaluation consumes.

Use [Burgers HLL](../../CFDLean/Exec/FV/Instances/BurgersHLL.lean) and its
[real refinement](../../CFDLean/Exec/FV/Contracts/Blocks/HLLX/Refinement.lean)
as an example. Check equal states, area reversal with exchanged traces,
coincident and asymmetric signals, the selected rate under a failed CFL
guard, and the prescribed-boundary path. Test omission of the optional
selector to preserve the established default. Document the supported
model, mesh, reconstruction and integrator combinations in the
[case-file guide](case-files.md). Record path metadata through the
[manifest schema](manifest-schema.md) and link any conditional guarantee
to its [composable witnesses](../concepts/composable-guarantees.md).

In the [advection flux control](../../CFDLean/Verification/ContractsFluxControl.lean),
upwind and Rusanov give the same physical flux for equal traces. At a timestep
that exceeds the selected Rusanov CFL, the Rusanov step produces a negative
component. The weighted balance still holds, so a bound claim needs the
stability witness for the selected transfer.
