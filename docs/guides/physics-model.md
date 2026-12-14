# Add a physics model

1. Start in [Physics](../../CFDLean/Physics/Euler/State.lean). Define the conserved state, its admissible domain and the physical flux. Use the Euler state/flux split and the scalar [Burgers flux](../../CFDLean/Physics/Burgers/Flux.lean) as examples. Add wave-speed, spectral, entropy, source or diffusion operations only when a specified scheme consumes them.
2. Freeze the scientific model and intended claims through the [milestone workflow](proposal-to-acceptance.md). State units, domain hypotheses and the scope of admissibility. Separate physical flux identities from numerical positivity or entropy claims with CFL conditions.
3. Prove relevant exact-real state and flux identities. Implement `FV.Model` in the [shared kernel](../../CFDLean/Exec/FV/Kernel.lean) with the required state operations and component view. Prove pack and unpack agree with the state, and justify the selected-trace rule when admissibility is checked. Register the model through the applicable driver and [case-file schema](case-files.md). Reuse generic flux, assembly and time composition. Keep solver traversal in those shared components.
4. If execution is in scope, implement the narrow executable model adapter and prove refinement using the [FV1D array contract](../../specifications/FV1D-array.md). Add constant-state and interface controls, a domain-boundary case, and an independent physical benchmark with stated tolerances such as the [Euler density wave](../../benchmarks/fv1d/README.md).
5. Record results in the result map and theorem catalog. Add or update the model capability and cite the accepted or pending evidence for its exact scope. Run the [local validation commands](../getting-started.md).

See [composable guarantees](../concepts/composable-guarantees.md) for the witnesses that the assembled path and machine manifest consume.

The [model and flux control](../../CFDLean/Verification/ContractsMultiBlock.lean)
checks that Lean rejects a scalar advection transfer attached to the Euler
model. The [Euler step fixture](../../CFDLean/Verification/ContractsC1Euler.lean)
uses the three-component Euler state through the same shared assembly.
