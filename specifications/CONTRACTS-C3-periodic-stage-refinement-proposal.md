# C3 · Refine the shared periodic 2D stages directly

The periodic advection and Burgers real refinements derive SSPRK2 and SSPRK3 from the shared stage and the readout of the scalar blend. The Forward Euler refinement preserves the existing statement and real reference. The real zero supplied-factor result follows directly from `supplied` and `reconstruct` on the same indexed geometry. It uses zero annihilation and additive identity under the real arithmetic instance.

## Principles compliance

Apply principles 2, 7 through 12 and 18 of the [repository principles](../roadmap/PRINCIPLES.md). Qualify the exact Lean statement types and the proof closure of each migrated result. The SSP closures exclude the four old whole-SSP functions. The zero supplied-factor closure excludes both old Forward Euler bodies. Preserve the existing archived periodic and seam replay controls before removing the old function definitions.

## Forward Euler refinements

The advection and Burgers FE proofs identify the shared ordered residual and transfer it to the real step through the existing periodic mesh and residual refinements. The FE and SSP statements keep the original hypotheses and conclusion. The closure audit rejects both historical FE definitions and the historical supplied-factor step as dependencies. The pinned compile and U2 tests continue to check agreement at the binary64 driver boundary.

## Archive checkpoint

Before retiring the old periodic step functions, record the already compared input words, stage CFL observations, timestep and final output words for all 36 driver combinations. The artifact records the exact solver behavior on uniform and sheared periodic grids for both equations and all three supported time choices. Compare the same live driver observations to this pinned replay when the old function bodies leave the active package.

## Shared periodic SSP successors

The advection invariant and supplied-factor statements use the same
shared Forward Euler operator at each tableau stage. The advection statement
preserves constants and total amount under both SSP methods. For Burgers,
the general supplied-factor statement records the real shared step under
the indexed-to-cell correspondence, and the zero-factor theorem reduces it
to first order without calling the historical stage wrappers.

The [stage archive disposition](CONTRACTS-C3-periodic-stage-dispositions.json)
pins the original MD and KU2 declarations and their exact types. Its shared
successors are subject to the trust and transitive dependency checks before
the corresponding historical entry points can be removed.

## Candidate retirement

The active periodic drivers use the shared tableaux. The candidate removes
the six previous SSP entry points, the three Forward Euler wrappers and the
old scalar blend. The archive disposition records the 20 affected theorem
bindings, original types and result IDs. The shared ordered residual and
the real reconstruction witnesses support the live stepping proofs.
The arbitrary supplied-factor comparison still uses the independent
ordered transfer and residual as its reference. The indexed blend evaluates
the shared `FV.blend` at each stored cell.

The live-stage observation program uses the normal driver. The paired
compiled replay evaluates the historical stage entry points at the pinned
archive and compares every recorded word. The rational oracle controls run
on the shared schedule with the same expected results, including the
relabelled Burgers topology and the stale-factor rejection control.
