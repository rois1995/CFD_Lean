# C3 · Bind the Burgers propagation certificate to shared FV

Build on the [shared FE checker](CONTRACTS-C3-burgers-fe-proof-proposal.md) and [earlier verdict crosswalk](CONTRACTS-C3-Burgers-checkers-proposal.md). The active propagation path will bind every decoded input and successor to the shared periodic step. Keep the existing accepted complete list of prefix bounds, exact-real reference, fixed step, invariant range and CFL assumptions.

## Principles compliance

Apply principles 2, 9–12 and 18 of the [repository principles](../roadmap/PRINCIPLES.md). Use one step checker, the existing periodic cell formula, the mathematical Rusanov refinement and the previously checked recurrence for the weighted distance. The executable checker preserves the budget and success criteria of the complete-result crosswalk.

## Evidence

1. Prove `uniformBurgersFirstOrder_refines` directly for the shared step and use it in `checkPropagation_sound` and `checkPropagation_shared_sound`. The latter retains its original statement, including the complete successor word linkage and exact trajectory readout. Preserve the existing E0 refinement statement through its intermediate equality. This step makes no change to the signed problem statements.
2. The [Lean closure check](../benchmarks/ReviewCases/C3FVDependencyClosure.lean) checks that the active propagation checker and proofs no longer reach `eulerStepArray`. The remaining legacy reference names in the SSPRK3 chain, its accepted comparisons and historical benchmarks keep their own migration obligations.
3. Qualify against the pinned native propagation replay and independent exact oracle. Check the original one-step CFL boundary, fixed-step and long trajectories, all prefix bounds, and the original shape, box, word and budget rejection controls. Preserve archival source comparisons with exact active source pins.
