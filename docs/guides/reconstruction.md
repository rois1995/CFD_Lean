# Add a reconstruction

For changes to the slope rule inside an existing reconstruction, see [Add a limiter](limiter.md).

1. Start with the [oriented trace interface](../../CFDLean/Discrete/Periodic/Reconstruction.lean). A reconstruction consumes geometry and field values and returns the owner-side and neighbor-side trace in the agreed orientation. Record stencil indices, seam handling, distances and exceptional cases in the scientific proposal and freeze the method-specific contract.
2. Prove exact-real constant preservation and the polynomial reproduction, limiter bounds, TVD or trace admissibility the contract promises. State width and geometry hypotheses. Use the [WENO scope](../../specifications/FV1D-WENO-reconstruction-proposal.md) and [limiter proof map](../../references/Burgers-B3b.md) for examples of different proof obligations.
3. Bind the reconstruction through the shared trace interface and applicable driver and [case-file schema](case-files.md). Pass the selected traces to an existing numerical flux and reuse the [shared reconstructed update](../../CFDLean/Exec/FV/Contracts/ReconstructedUpdate.lean) when its premises hold. Keep the transfer signs and volume-weighted accumulation in the shared assembly.
4. If running the method is in scope, extend the appropriate shared trace adapter, such as [1D reconstruction](../../CFDLean/Exec/FV/Reconstruction1D.lean), and prove exact-real refinement. Add uniform parity, a nonuniform periodic seam case, appropriate invalid-state controls and independent reference replay.
5. Update the result map, theorem catalog and the scoped reconstruction capability. Run the [local validation commands](../getting-started.md).

See [composable guarantees](../concepts/composable-guarantees.md) for the witnesses that the assembled path and machine manifest consume.
