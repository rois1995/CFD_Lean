# C3 · Bind the Burgers FE certificate directly to shared FV

Follow the [Burgers checker crosswalk](CONTRACTS-C3-Burgers-checkers-proposal.md). Its universal verdict equality binds all old and shared FE inputs at the intermediate revision. The active FE checker now evaluates both the native and exact rational inputs through the shared uniform periodic step. Keep the existing public checker's Boolean interface and budget behavior.

## Principles compliance

Apply principles 2, 9–12 and 18 of the [repository principles](../roadmap/PRINCIPLES.md). Use one checker guard and budget comparison with a proof parameterized by its respective evaluation functions. Prove the rational-to-real cast for the actual shared FE operation. Its cell formula uses the existing periodic face indices, Rusanov transfer and executable update profile, including empty and singleton arrays.

## Evidence

1. Keep the existing declared types and accepted axioms, including `real_shared_cell_bound`. Use the direct shared proof from `sharedCheckStep_sound` and `cast_shared_step`. The [closure check](../benchmarks/ReviewCases/C3FVDependencyClosure.lean) covers the active checker and bound and rejects references to `eulerStepArray`.
2. Keep the earlier unmodified dependency bytes under their exact archive revision. The historical verifier projects the scoped, digest-pinned active files to those bytes when checking earlier claims. Reuse the existing E1 native, exact and error-budget controls, plus the paired current checkout replays, to qualify the unchanged Boolean and observation.
3. Keep the old exact named step and legacy statement types until propagation, the SSPRK3 checker, and the historical theorem and benchmark registries have completed their own migration. The existing verdict equality and raw pins remain checked.
