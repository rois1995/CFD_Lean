# C3 Euler interval checker archival amendment

This amendment follows the [C3 freeze](../reviews/CONTRACTS/C3-Contract-Freeze.md) and the [direct shared proof](https://github.com/rois1995/CFD_Lean/pull/264). It retires the superseded Euler interval checker from the active shared FV library. The historical statements, source and exact replay working tree remain available at `34ee30775baa0a41d73f01f24f5ed03010ded06d`. The [result map](CONTRACTS-C3-E1E-archival-results.json) binds the retirement evidence and the two live verdict theorems.

## Principles compliance

Apply [principle 12](../roadmap/PRINCIPLES.md) to historical references and principles 2, 9, 11, 14 and 18 to proof bindings and executable provenance. Keep the shared Euler step, generic interval checker, stage audits, materialization, operation order and public certificate behavior. The same Float words, parameters, `Limits` and timestep observations enter the same production checker. No additive replacement copy of a retired numerical or proof path is permitted.

## Historical and live dispositions

| Affected binding | Active disposition | Historical disposition |
| --- | --- | --- |
| E1E-1 stage admissibility | Keep the parameter, interval square-root, state audit and speed lemmas used by the shared path. Use `sharedEulerStage_admissible` for the admissible shared stage. | `eulerStage_admissible` remains bound to the legacy stage at the pinned checkout. |
| E1E-2 legacy trace soundness | Keep the state packing and unpacking identities and `firstOrderEuler_valid_irrelevant`, which support the active crosswalk. Use `sharedAuditedEulerStep_fits` and `checkSharedEuler_sound` for active enclosure and accepted verdicts of the same scope. | Archive `auditedEulerStep_eq`, `auditedEulerStep_fits`, `eulerAdapter_sound` and `checkEuler_sound` with their exact types and reached implementation. |
| U3-E1E-A | Active certificate proofs use the shared stage and its independently proved bounds. | Keep `sharedAuditedEulerStep_eq` with the original equality proof at the pinned checkout. |
| U3-E1E-D, U3-E1E-F and U3-E1E-B | Keep the three original live statements and exact raw types. Use the reviewed direct proofs. Add the separate live first-rejection and suffix-stability statement, `checkSharedEuler_rejection_iff`. | Keep the original result map, audit and native replay pinned. |
| E1E-SHARED-COST and E1E-SHARED-REBIND | Keep `sharedEulerStep_compiled`, the shared native materialization and the accepted performance gate. Confirm identity of the reached executable expressions of `checkSharedEuler`. | Keep `checkSharedEuler_eq` and its full-result legacy comparison at the pinned checkout. |

The live refinement in `DyadicEvidence.euler_real_dispatch` unfolds the actual shared reference directly. It still proves the same statement. The Euler spatial FE specification, implementation and refinement witnesses that other migration groups still consume remain in their current scope.

Before updating the active catalog, record the archived declarations with their milestone/result identifiers, exact type and source revision. Verify them against the archived catalog and raw-type inventory at the pinned checkout. Check live theorem types and provenance against the current audit. Remove archived-only names from the active theorem index and active raw-type inventory through the repository's reviewed regeneration procedure. Preserve the accepted archived raw types and evidence files at the historical revision. Do not satisfy a live theorem lookup with the archived theorem data. Update the E1E and U3 pin checks at their affected call sites and retain all source and raw-type checks for other results.

## Executable crosswalk and replay

Remove the legacy `eulerStage` and `auditedEulerStep` from `EulerInterval.lean` and remove `intervalEulerStep`, `eulerExact`, `eulerAdapter` and `checkEuler` from `EulerIntervalTrajectory.lean`. Remove equality and soundness proofs whose remaining purpose is the historical comparison. Keep the executable, theorem and compiler replacement closure of the shared checker. The note accompanying the candidate must list the removed declarations and compute its difference from the accepted predecessor's active executable closure.

Remove `E1EulerIntervalReplay` and its Lake target from the active repository. The active `E1SharedEulerIntervalReplay` handles a trace in the existing verdict JSON format and exercises the live shared checker. Keep native production and oracle checks separately. Build both original checkers at the functional archive with the Lean v4.36.0 pin and archived dependency manifest. Replay the frozen corpus and any new digested negative controls against each archived entry point and the live executable, comparing acceptance summaries and ordered first rejection exactly. If a standalone verdict adapter is needed at the archive, pin it by hash and limit it to reading the shared trace format and calling the archived checker.

Read [the paired cost acceptance](../reviews/KERNEL-UNIFY/E1E-Shared-Checker-Acceptance.md) for the frozen six rows. Build the legacy cost executable against the pinned source `e9a9722259a5741fc3997c0d9712244f2e96b534`. Its harness is the `benchmarks/U4EulerCost.lean` archived at the functional checkout so the `--whole-legacy` entry point stays identical to the accepted comparison. The harness SHA-256 is `4cb7662396df9aeed22541dca9747b0a4390df7737929db13e33536b2970a0d6`. The live harness retains `--whole-shared`. Run both compiled samples interleaved in the same CI job and verify all six verdicts and the 1.2× gate. Record both checkout and executable hashes, compiler identity and flags, bare runtime identity and runner context. Keep the historical profiling modes with the pinned harness.

## Acceptance checks

1. Reproduce the original statements, type pins and archived replay from the functional archive. Confirm its two checker paths agree. Audit and replay the new active proofs independently at the proposed integrated revision.
2. Confirm zero reaches from active driver, checker and verdict proofs to the retired definitions using the Lean dependency graph. Confirm the full executable closure is unchanged, including compiler simplifications and pinned core or package dependencies. Compare retired whole definitions and named stage bodies against newly reached live expressions to catch renamed or inserted copies.
3. Compare every accepted or rejected result on the pinned corpus and digest-bound supplementary inputs, including positive prefixes and same-length suffix mutations. Run the existing native Euler manifest fixtures and verify the accepted digest and serialization.
4. Retain the same-runner performance threshold and preserve the release scope. Verify old-only benchmarks have no active build registration and current guides point to the archived revision for historical instructions.
