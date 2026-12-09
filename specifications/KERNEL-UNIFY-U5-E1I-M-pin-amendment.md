# U5 · E1I-M audited limiter pin amendment proposal

**Decision requested.** Freeze the next direct-interval binding in the
[U5 plan](KERNEL-UNIFY-U5-proposal.md#accepted-checker-migration-inventory).
It covers the accepted [E1I-M](E1I-M-results.json) uniform periodic Burgers
MUSCL Forward Euler and SSPRK3 certificates, including the internal SSPRK2
witness and the existing case-only driver controls. The completed
[E1I-B acceptance](../reviews/KERNEL-UNIFY/U5-E1I-B-Acceptance.md)
provides the dyadic and relational foundations.

## Principles compliance

- Apply [Principles §§1–2 and 11](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof).
  Preserve the inherited statement types, the accepted exact discrete
  trajectory, the binding to the observed native words and the bound at
  every accepted prefix.
- Apply [Principles §§7, 10 and 17](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable).
  Reuse the shared periodic stencil, indexed reconstruction and transfer,
  checked branch decisions and labelled FE/blend interpreter. Keep each
  audit before the operation that consumes the audited operand.
- Apply [Principles §§12, 14 and 18](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added).
  Preserve the reference checkers and historical native and driver evidence
  for comparison, pin the replacement and measure both executables on
  the same runner.

## Accepted baseline and replacement boundary

The proposal base is `dc4dabeff4aebe1ffc4d631cb1feffcc0abcd548`. Retain the
[E1I-M acceptance](../reviews/E1I-M/Acceptance.md), [U3 acceptance](../reviews/KERNEL-UNIFY/U3-E1I-M-Acceptance.md),
[U3 bindings](KERNEL-UNIFY-U3-E1I-M-bindings.json), and [U4 successor ledger](KERNEL-UNIFY-U4-helpers-bindings.json).
The direct comparison pins below supplement the full inherited inventories.

| Path | SHA-256 |
| --- | --- |
| `CFDLean/Exec/E1/DyadicRelation.lean` | `46c591dfcfa6ba482e0292d7cf6f28641c28956cfbb13ccfeed309b82f594ae3` |
| `CFDLean/Exec/E1/IntervalKernel.lean` | `42df3e3eba72b7ffd8aa3d9fa5936dec70fae3e987c2d01bfb321770f9944dc7` |
| `CFDLean/Exec/E1/IntervalTrajectory.lean` | `5cc0c1cfa2d5d5d69ea4595c42cc76d8c588463a3f39a9573538b625d36f996f` |
| `CFDLean/Exec/E1/IntervalLimiter.lean` | `a589a07121644c3c2e5e8bc6d19f5dfaf0324fb3fcef1eda629d3df93775c794` |
| `CFDLean/Exec/E1/SharedIntervalLimiter.lean` | `83758e9904df0dfb6a77bb35cd86fb34cb58c9b97932874874e5815f1ae182f4` |
| `CFDLean/Exec/E1/SharedLimiter.lean` | `a57439127ede5db3884dbc044bf8083cbf66eb1538c772ec1114630a3022ce69` |
| `CFDLean/Exec/FV/KernelRelation.lean` | `06860f1c50c7ca6eb9f7a1ec0965ba58e678e6a5a935e2efc9c743ff559f0857` |
| `CFDLean/Exec/FV/TableauRelation.lean` | `bfaa64f1bcaa8ff80ee9c1fec86d081087ad1def930b1d377475cc361ba165d1` |
| `CFDLean/Exec/FV/IndexedPeriodicFE.lean` | `ee00d7045c146b3bc8e4a503666b9baa7a29d164e465c23efbccc82bf96a0970` |
| `CFDLean/Exec/FV/SpatialCompatibility.lean` | `a57058cd9af50e77dbf8a800cdf65f6e15b7f7b615aa500216d11b81490982f6` |
| `FVMain.lean` | `a0f45e32aed3ea13c029dba7f959e1777fea779ef47f6435f923eab414f2443b` |
| `benchmarks/E1IntervalLimiterReplay.lean` | `9888c037a85491d854ead4ee2cb751d5d404c69fb53862e2a83835e584e6d5eb` |
| `benchmarks/E1SharedIntervalLimiterReplay.lean` | `142ebb493b4fc6c38f57e3689068d93c88290660711ac04fc81662d5124dfd97` |
| `benchmarks/ReviewCases/e1im_muscl_oracle.py` | `0ba0d9eab370b6a1bb6608ed3dc26eb5586ccb4d0767500897af155c623cd1ed` |
| `benchmarks/ReviewCases/e1im_driver_replay.py` | `75d4552f6595c5c652728b7697aaf32337a031d4c96fa29c2f06f96e4733d6c6` |
| `scripts/replay_e1_shared_interval_limiter.py` | `ef66c3f7851780c63a67e6282f070e09399e2277bcb7b35020ba5bc47edd5eef` |
| `.github/workflows/lean-verification.yml` | `cdecf9a2162e88751839e414a48760e9dcfa35f0cc86198a8857ef34d31d87f2` |
| `lakefile.toml` | `149f09a087ac45d87554360e438f3810b0fbad733dfe78bfec389062d295b7ae` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lake-manifest.json` | `15607fa372b965d83bd80517c694e8dddf7ea9841212572e828ca8814c9f0f06` |

Use the legacy `checkMuscl`, `musclAdapter` and `auditedStep` from
`IntervalLimiter.lean` as §12 references. Keep the existing indexed
`E1M.sharedLimiterStep`, `sharedMusclStep`, exact reference and coefficient
words. Place the direct audited composition, adapter and checker in
`SharedIntervalLimiter.lean`. Once whole-result equality is established,
have `sharedAuditedStep`, `sharedMusclAdapter` and `checkSharedMuscl`
delegate to the U5 definitions and remove the superseded U3 bodies.
Preserve the accepted U3 names and checked types, including
`sharedAuditedStep_eq`, `sharedAuditedStep_fits` and
`checkSharedMuscl_sound`.

Rebind the in-scope `intervalEvidence` call in `FVMain.lean` to the direct
checker and import its module. The only driver source edits allowed are
this import and the single call replacement inside the existing capacity
guard. The flag pairing, case-file schema, scope predicate, serialized
evidence and provenance checks stay pinned. Record the before-and-after
call sites and verify that the legacy checker's remaining callers are
reference and replay paths. The E1M exact checker and the other E1
dispatches and certificate formats keep their accepted bindings.

## Audited inclusion and equality

1. Reuse `Eval` inclusion, `audit_guard_agrees` and `limiterSlope_fits`
   for the actual left and right owner differences and their product.
   Preserve the accepted product sign rule for Van Leer and Van Albada,
   including strict positivity, nonpositivity and uncertainty. Audit in
   the existing cell order at each consumed FE stage. Preserve the
   unaudited path for limiters whose reconstruction does not use this guard.
2. Instantiate the shared lift, transfer and uniform-scalar advance
   relations for the reconstructed periodic traces. Use the actual indexed
   FE step equality and the accepted periodic gather order. Generalize
   the shared tableau relation to relate successful `Except` evaluations
   to the exact reference with matching labels, input slots and
   coefficients. Prove the slot property on the existing evaluator.
   Include FE and SSPRK3 and keep the internal SSPRK2 witness. Successful
   audits justify the branch relation, and successful final collection
   gives actual endpoint enclosure. The general scatter and mass-solve
   instance coverage stays on the generic interval qualification track
   before U5 acceptance, since the accepted uniform profile uses gather
   and its own negation and division order.
3. Prove equality of the complete audited result and adapter to the
   original legacy references, including the first stage failure. Bind
   `AdapterSound` from the relational proofs and reuse `Interval.check`
   and its trace theorem with the accepted precision, initial decoding,
   width, coefficient, resource and budget validations. Prove equality
   for the full checker input, with identical ordered summaries or
   identical rejection reason and first failing prefix.
4. Bind exact predecessors and successors in the U5 E1I-M ledger and
   structurally check the permitted declarations, imports and driver call.
   Preserve the archived U3/U4 and E1I-B blobs, ledger hashes and replay
   checks. Permit the new `lakefile.toml` target only as an exact append
   after the E1I-B registration. Permit the dedicated Integration replay
   and upload only as an explicit addition to the previously pinned
   workflow, preserving the existing E1I-B replay block. Require the exact
   successor digest and use the same narrow successor rule for overlapping
   live-source checks. A shared proof-module extension must preserve the
   existing declarations and their checked types.

## Acceptance checks

- Compare pinned baseline and replacement executables against the independent
  rational oracle for all 18 signed controls. Keep the reduced Van Albada
  SSPRK3 comparison and the plateau, constant, guard-transition, underflow,
  tampered-word and undefined-division controls. Compare enclosures, words,
  summaries and ordered failures. Include a later-stage audit rejection
  after an earlier stage succeeds.
- Rebuild the baseline driver from the proposal base and replay all 25 pinned
  cases against the replacement driver. Preserve the accepted per-prefix
  bounds for 19 cases, the first plateau rejections at prefix 2 in two
  cases and all four scope dispositions. Check the original flag, schema,
  provenance and legacy certificate controls.
- Pair the accepted 4,096-cell, 64-step Van Albada SSPRK3 trace at precision
  80 on one runner, with the original initial data, steps, width and budgets.
  Archive numerical results and checker times for both builds. Require
  a candidate-to-baseline ratio at most 1.2× or a separately recorded
  independent exception before accepting the driver binding.
- Record the frozen proposal, source trees, dependency, fixture, toolchain
  and executable digests, normalized replay and runner context. Preserve
  every inherited pretty and raw type and run the applicable trusted
  comparator checks. Require Integration, Documentation and independent
  acceptance on the exact candidate revision.
