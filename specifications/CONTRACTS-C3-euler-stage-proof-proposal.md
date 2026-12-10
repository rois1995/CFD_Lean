# C3 · Bind the interval stage to the shared Euler operator

The [first Euler retirement](CONTRACTS-C3-E1E-archival-proposal.md) moved the runtime checker to the shared generic engine and kept the old numerical reference reproducible at the archive commit. The interval stage fit proof still used the older 1D implementation as an intermediate. Change that proof to target the shared step directly.

## Principles compliance

Apply [principles 2, 9, 11, 12 and 18](../roadmap/PRINCIPLES.md). Use the existing first-order reconstruction, periodic gather, shared Rusanov transfer and executable profile. Connect the shared step's two oriented transfers to existing scalar and Euler enclosure lemmas. Every exported statement retains its type. The runtime checker, arithmetic order and failure vocabulary retain their existing behavior.

## Evidence

1. Prove the direct cell formula for the shared uniform FE operation, including the match of the incoming periodic index and the exact selected Rusanov transfer. Use it for both interval and real evaluation. Retain the interval pressure and admissibility audit.
2. The [Lean dependency audit](../benchmarks/ReviewCases/C3FVDependencyClosure.lean) checks that `sharedAuditedEulerStep_fits` and `checkSharedEuler_sound` have no references to `FV1D.face` or `FV1D.stepArray` in their complete proof and compiler dependency closures. The pinned raw declaration types and standard permitted axioms still apply.
3. Keep the archived statement and exact source projections reproducible. Qualify the live checker against the functional archive with the same word-level verdicts, including its negative controls, and with equality of the executable closure against the accepted baseline. The bridge theorems used by the manifest's current driver binding and the remaining references to the original 1D implementation stay on the C3 inventory for migration.
