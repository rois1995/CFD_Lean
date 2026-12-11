# C3 · Refine the shared periodic 2D stages directly

The periodic advection and Burgers real refinements now derive SSPRK2 and SSPRK3 from the shared stage and the readout of the scalar blend. Keep the existing statement types and math reference. The proofs reuse the existing Forward Euler refinement, which still compares with the historical Forward Euler routine. The real zero supplied-factor result follows directly from `supplied` and `reconstruct` on the same indexed geometry. The proof uses zero annihilation and additive identity, so its scope does not extend to an arbitrary binary64 value.

## Principles compliance

Apply principles 2, 7 through 12 and 18 of the [repository principles](../roadmap/PRINCIPLES.md). Qualify the exact Lean statement types and the proof closure of each migrated result. The SSP closures exclude the four old whole-SSP functions. The zero supplied-factor closure excludes both old Forward Euler bodies. Preserve the existing archived periodic and seam replay controls before removing the old function definitions.

## Forward Euler refinements

The advection and Burgers FE proofs identify the shared ordered residual and transfer it to the real step through the existing periodic mesh and residual refinements. The FE and SSP statements keep the original hypotheses and conclusion. The closure audit rejects both historical FE definitions and the historical supplied-factor step as dependencies. The pinned compile and U2 tests continue to check agreement at the binary64 driver boundary.

## Archive checkpoint

Before retiring the old periodic step functions, record the already compared input words, stage CFL observations, timestep and final output words for all 36 driver combinations. The artifact records the exact solver behavior on uniform and sheared periodic grids for both equations and all three supported time choices. Compare the same live driver observations to this pinned replay when the old function bodies leave the active package.
