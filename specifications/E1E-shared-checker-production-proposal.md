# E1E · Profile and qualify the shared Euler checker for production

**Decision requested.** Freeze the E1E checker-cost follow-up on
`e9a9722259a5741fc3997c0d9712244f2e96b534`. Qualify the shared first-order
uniform periodic Euler checker for both Forward Euler and SSPRK3 before
changing the production binding in `fv1d`. The
[U4 cost disposition](../reviews/KERNEL-UNIFY/U4-Acceptance.md#open-e1e-ssprk3-cost-item)
requires a same-runner ratio of at most 1.2×. The
[U5 acceptance](../reviews/KERNEL-UNIFY/U5-Acceptance.md#retained-checker-dispositions)
retains `checkEuler` in the production certificate until that gate passes.
The [result map](E1E-shared-checker-production-results.json) records the
performance and rebinding claims.

## Principles compliance

- Apply [Principles §§1–2 and 11](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof).
  Preserve the checked statements, the exact-real discrete trajectory and
  the binding to recorded binary64 words.
- Apply [Principles §§7, 10 and 17](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable).
  Reuse the shared periodic indexed FE kernel, arithmetic profile and
  labelled tableau. A compiled specialization must be proved equal to its
  shared definition. Preserve component and floating-point operation order.
- Apply [Principles §§12, 14 and 18](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added).
  Compare against the pinned production checker on the same runner before
  switching dispatch. Use historical references for proofs and replay.
  Keep precision, interval admissibility and rejections at their existing
  boundaries.

## Baseline and call sites

The current E1E production dispatch is the single `checkEuler` call inside
the Euler branch and capacity guard of
[`FVMain.lean`](../FVMain.lean). The shared entry point is
`checkSharedEuler` in [EulerIntervalTrajectory](../CFDLean/Exec/E1/EulerIntervalTrajectory.lean).
Both use the same `Interval.check` trajectory validation.
`checkSharedEuler_eq` equates the whole dependent result with the accepted
checker. After qualification, the production call selects the shared checker.
The older `checkEuler` path participates in checked proofs and the
[E1E native replay](../benchmarks/E1EulerIntervalReplay.lean). Audit those
remaining uses before proposing a deletion. A later source retirement
must carry its proof and replay dependencies and preserve their revision
pins.

The first-order uniform native reference uses the array `stepArray`
through `eulerForwardEuler`. The shared native route schedules
`sharedEulerFE`, with the existing `csimp` rewrite to the indexed array
kernel, and uses the same componentwise blend. The audited dyadic route is
already on the shared fallible tableau. The
[U4 measurement](../reviews/KERNEL-UNIFY/U4-E1E-Paired-Cost.md#interpretation)
identifies a slower isolated Float schedule and a faster isolated audited
first step. It leaves attribution of the full-trajectory slowdown open.

The baseline and the existing [U3 E1E binding ledger](KERNEL-UNIFY-U3-E1E-bindings.json)
pin the proof, checker and replay dependencies. The direct transition pins
below supplement the inherited checks.

| Baseline source | SHA-256 |
| --- | --- |
| `CFDLean/Exec/E1/EulerInterval.lean` | `e37781e39f5beeb8c47af7f8418f7c6a9bb4da899863c880adfa8490cbd8f3e3` |
| `CFDLean/Exec/E1/EulerIntervalTrajectory.lean` | `b04c75e48aba145a2e1a7443543bcb6d05d9e7e7499b5387a92163363daf41fd` |
| `CFDLean/Exec/E1/IntervalTrajectory.lean` | `5cc0c1cfa2d5d5d69ea4595c42cc76d8c588463a3f39a9573538b625d36f996f` |
| `CFDLean/Exec/FV/EulerCompatibility.lean` | `1bfee7118c998bb8314776051acc49f10ba7e5272f960fea2780018db2200f10` |
| `CFDLean/Exec/FV/IndexedPeriodicFE.lean` | `ee00d7045c146b3bc8e4a503666b9baa7a29d164e465c23efbccc82bf96a0970` |
| `CFDLean/Exec/FV/Periodic1D.lean` | `b8da5fa3c18a990bda46285c5eb2b29a82b3487873e2d5d02319b44a61f02678` |
| `CFDLean/Exec/FV/Tableau.lean` | `0c609a7f04c483bd3965ead4c4c1eae958312c4eabfa02f660ee93422cf2fca8` |
| `CFDLean/Exec/FV1DUnifiedSSP.lean` | `b25bcb210b02d941ae2439020095a6792c7979ef0602332933b72f298a845370` |
| `FVMain.lean` | `806e4b1230365fb5cd6c814ada6083665b21d87531ebce3a198f768fc3df5a2f` |
| `benchmarks/E1EulerIntervalReplay.lean` | `d0d57b413f70498ba954b152656856ae4e1dff065f5808d6ada795b07d5181c9` |
| `benchmarks/E1SharedEulerIntervalReplay.lean` | `52651da5c61b870ae974ddd28871092e1f2b4a94c55ffe75e9e6d1e1d5140333` |
| `benchmarks/U4EulerCost.lean` | `09c7cf0c8cf44ac2f041589c7f91d89c332ca0bf0df7b0fcde60980ca6af48a8` |
| `evidence/E1/u4-helpers-e1e-native-replay.json` | `67c49fa3db85a8db19b85357aa5f024461014d7007e51b22836f15e0654eead7` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lake-manifest.json` | `15607fa372b965d83bd80517c694e8dddf7ea9841212572e828ca8814c9f0f06` |

## Measurement and allowed implementation

1. Reuse the six frozen U4 traces (three FE and three SSPRK3) and its two
   evaluator observations. Extend the existing benchmark or add a
   test-only harness under `benchmarks/`. Measure the complete checker
   independently and time, across every consumed prefix, native successor
   recomputation, decoding and bitwise word validation, audited enclosure
   propagation and exact summary/budget checking. Attribute setup and
   materialization separately. Include the first failing prefix and its
   completed phases on rejected cases. Force the observed arrays and
   results before stopping their timers.
2. Run an instrumented replay only after comparing its result to the
   original full checker. Reuse existing executable operations and
   preserve validation order. Treat instrumented timings as diagnostic
   and use uninstrumented full-checker timings for the 1.2× gate.
   Reuse the [U4 harness and same-runner procedure](../reviews/KERNEL-UNIFY/U4-E1E-Paired-Cost.md#provenance-and-checks).
3. Optimize the measured path within the shared Euler FE and scheduling
   definitions in `CFDLean/Exec/E1/EulerInterval.lean` and the shared
   adapter in `CFDLean/Exec/E1/EulerIntervalTrajectory.lean`. Reuse the
   existing indexed kernel and labelled tableau. The proposal authorizes
   a proved compiled specialization in that scope. A change to a wider
   FV layer or the generic trajectory checker needs a scoped amendment
   with the affected replay families. A private instrumentation hook, if
   needed inside an existing checker, also needs that amended scope.
4. Only after the replay and performance gates pass, replace the single
   E1E production call with the qualifying shared entry point. Preserve
   the same capacity and scope guards, serialization, defaults and
   observed words. No new production route may call the old unification
   reference. Keep original statements and inherited types pinned.
   Update the source verifier with exact scoped successors for changed
   pinned paths, the manifest and the new evidence ledger. Run the
   paired benchmark as a scoped job in the consolidated certificate
   workflow. Use temporary executable registration in the benchmark
   worktrees if needed.

## Acceptance checks

- Prove equality of the complete checker result for every accepted input,
  including identical errors and first failing prefixes. Preserve
  `sharedEulerAdapter_eq`, `sharedEulerExact_eq`, `checkSharedEuler_eq` and
  the existing soundness statement types or obtain a pin amendment before
  changing them.
- Re-run the accepted E1E fixture, independent oracle and case-only driver
  controls. Compare all recorded Float words, interval endpoints, exact
  summaries and output certificate payloads. Exercise the original
  admissibility, width, budget, malformed data and native word
  rejections, including both late-stage stops. Compare driver provenance
  to its own executable and source.
- On one hosted runner, build and run the pinned current production
  checker and the candidate on the same toolchain and fixture. Warm both,
  record two samples in opposite orders as in U4, and require the ratio
  of median uninstrumented complete-checker times to be ≤1.2× in each of
  the six native rows. Report evaluator observations separately. Archive
  revisions, commands, executable and fixture digests, raw timings and
  runner context.
- Confirm the post-change production call graph and record where the
  remaining historical bodies are used. Exact-head Integration,
  Documentation, the paired E1E qualification and independent
  implementation review must pass before merging the rebind. A failed
  benchmark leaves the production binding at the accepted checker and
  keeps the migration open.

The qualified scope is E1E certification for FE and SSPRK3. E1W-E, the
other Euler reconstruction paths and the v0.2.0 release have their own
scope and gates.
