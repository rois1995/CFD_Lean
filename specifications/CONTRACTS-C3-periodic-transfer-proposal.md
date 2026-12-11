# C3 · Share the periodic Burgers numerical transfer

The [U4 periodic cleanup](KERNEL-UNIFY-U4-periodic-cleanup-proposal.md) moved the time schedule onto the shared tableau and retained a legacy copy of the Burgers spatial transfer. Use the same oriented transfer in the actual periodic driver, the generic proofs and the accepted compatibility names.

## Principles compliance

Apply principles 2, 9–12 and 18 of the [repository principles](../roadmap/PRINCIPLES.md). Use the existing Burgers scalar model through the direction projection `area.1 + area.2` for `(1,1)`, and the existing profile which averages physical fluxes before applying that projection. The speed, central term, dissipative term and arithmetic order keep the same operations on the same operands.

## Crosswalk and replay

The shared model and transfer are `FV.Instances.burgersDiagonal` and `burgersDiagonalTransfer`. `Periodic2D.burgersModel` and `burgersTransfer` retain their types as names for these functions. The old `Mesh2D.PeriodicBurgers.flux` and `dissipation` are wrappers over those same definitions. Keep `flux_eqGeneric` and `flux_refines` with their established statements. For arbitrary `Scalar α`, `burgersDiagonal_eq_model` fixes every model field and `burgersDiagonalTransfer_apply` fixes both the averaging and the speed expression. The real refinement reuses that formula. The periodic driver helper takes the selected transfer directly. The `fv2d` dispatch still chooses the shared oriented Rusanov transfer for Burgers and the existing upwind transfer for advection. The closure audit rejects a dependency of the Burgers transfer or driver on the legacy `FV1D.burgers` model record.

Keep the [original U2 driver ledger](KERNEL-UNIFY-U2-driver-pin-bindings.json) and replay basis `c376a0b3f3aefc415a21c23bd97d29cb7f965001`. The current driver selects the exact shared transfer under the same periodic profile. Pin the changed instance, compatibility and refinement sources alongside the amended driver bytes. Qualify with native case and Float stage word comparisons, the independent periodic Burgers oracle and the complete U2 archive replay. Compare boundary-free seam, rate and failure-slot controls across supported reconstruction and time integrator options. Retain the whole-step, supplied-factor and rate migration entries in the C3 inventory until their separate dependency and replay gates pass.
