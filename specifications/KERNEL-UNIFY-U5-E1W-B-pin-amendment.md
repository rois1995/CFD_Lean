# U5 · E1W-B restart checker pin amendment proposal

**Decision requested.** Freeze the E1W-B restart binding of the
[U5 plan](KERNEL-UNIFY-U5-proposal.md#accepted-checker-migration-inventory).
This tranche provides the generic radius recurrence and instantiates it
for the accepted periodic uniform first-order Burgers Forward Euler and
SSPRK3 checks. Independent implementation approval of this tranche
qualifies the generic restart part of U5. The [E1W-B contract](E1W-B-results.json) governs the checker
domain, ordered word checks, budgets and qualification.

## Principles compliance

- Apply [Principles §§1–2 and 11](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof).
  Prove the one-step recurrence and the retained exact-real prefix bounds,
  with explicitly checked stage-domain and stability witnesses.
- Apply [Principles §§7, 10 and 17](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable).
  Reuse one restart scan, the shared indexed FV step, the labelled SSPRK3
  slots and the existing model-supplied contraction guard.
- Apply [Principles §§12, 14 and 18](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added).
  Preserve the legacy executable reference, the accepted certificate types,
  exact rational arithmetic and pinned replay provenance.

## Baseline and replacement boundary

The proposal base is `37934e310edd24b2018511851de501654d5d885b`. Retain the
[original acceptance](../reviews/E1W-B/Acceptance.md),
[U3 acceptance](../reviews/KERNEL-UNIFY/U3-E1W-B-Acceptance.md),
[U3 binding ledger](KERNEL-UNIFY-U3-E1W-B-bindings.json) and
[U4 successor ledger](KERNEL-UNIFY-U4-helpers-bindings.json). The direct
comparison pins supplement those inherited inventories.

| Path | SHA-256 |
| --- | --- |
| `CFDLean/Exec/E1/RestartArithmetic.lean` | `2a5d6cea74a7b519071fc9402a2eb6f1870c1a7c3e513bc5d60978ef28a6b01d` |
| `CFDLean/Exec/E1/RestartChecker.lean` | `cb886d15a64123898f4cae7f46d054e37cf70f9b1a7b3a693f777c53a7e42a43` |
| `CFDLean/Exec/E1/RestartGuard.lean` | `562e17ce965c465b939fd9441f8fb2d56f3a51796c51ddbcce12377b260d0596` |
| `CFDLean/Exec/E1/RestartSoundness.lean` | `b159865345059e0dc133243443c27a9806154d70f3d83dbefc11a5a8f299cca7` |
| `CFDLean/Exec/E1/RestartTrajectory.lean` | `f196a3163fb795f08eb7200a314d46acb6563d5308e2bc9aefc6aec20b760a89` |
| `CFDLean/Exec/E1/SharedInterval.lean` | `8e0cf24338bb74b5e23858c93c23584386daf4640ec08a16bcfaccb88faffb1c` |
| `CFDLean/Exec/FV/SSPRK3Slots.lean` | `9ac8753efc172ed2f8f7b594c555018d7d68b9f58aabf81c3c19301ef877898f` |
| `CFDLean/Schemes/Burgers/RestartContraction.lean` | `9b20db2dd168b142a54cae9ea75ca05a80a1fdfef3592ccef159ade00833d682` |
| `CFDLean/Time/L1Contraction.lean` | `ca1579da5c9ea7e2552f660996e0d843ce0b106d2209fb43f8931b0e9c8fb9ab` |
| `benchmarks/E1WBReplay.lean` | `ed3aa8121c37ad8b82478320be0743f770face903e5a8b7a3151cf5863659885` |
| `benchmarks/E1SharedWBReplay.lean` | `7249dcd670a91c12ee78e415de404946eb0f97fa74d360f72e17e5cd4db697c7` |
| `benchmarks/ReviewCases/e1w_b_burgers_oracle.py` | `a3e5640fbba90417cae6f6c8f84d70d172f17bc8d3297b740734349ec0b156e2` |
| `benchmarks/ReviewCases/e1w_b_compiled_replay.py` | `286f6b45ae350308691cb332668b7eea50370bea22c57fac5fe176ce44c774d3` |
| `scripts/replay_e1_shared_restart.py` | `bc6ace643e585ce1516ff918d4e4d7804a4a26bd3922d7284eefb42f13f05893` |
| `.github/workflows/e1w-b-compiled.yml` | `a01de63f8bf1aaa73ea140601b8b7162b57ef06bb81e3dfa9df2452f6c586e1a` |
| `lakefile.toml` | `549383b82edb2a54c3e1e2bc4d32107f62cd1ede96a223ba151cecbb73f7023d` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lake-manifest.json` | `15607fa372b965d83bd80517c694e8dddf7ea9841212572e828ca8814c9f0f06` |

Add the recurrence and its soundness theorem in
`CFDLean/Exec/RestartRadius.lean` (module `CFDLean.Exec.RestartRadius`).
Its imports are limited to Mathlib arithmetic, order and proof modules
and their transitive Lean and Mathlib dependencies. The import closure
contains no CFDLean modules. `RestartChecker.lean` imports the generic
module. The only Lean changes are the new generic module and the two
binding files `CFDLean/Exec/E1/RestartChecker.lean` and
`CFDLean/Exec/E1/RestartSoundness.lean`. All other pinned Lean files
remain byte-identical.

Reuse the proof-carrying selection of native stages,
rational FE and rational step, and the existing trace traversal. The
approved edits to `RestartChecker.lean` are the import, use of the shared
radius operation at the current update, and the U5 checker definition and
compatibility proofs. Preserve the name and signature of `checkShared` as
a delegate to the U5 checker and remove its superseded body. Keep `check`
as the §12 reference through the legacy kernel selection. Keep the
accepted `checkShared_eq` and `checkShared_sound` types and all accepted
public structures. In `RestartSoundness.lean`, prove the retained prefix
result using the generic recurrence and add the U5 entry-point proof.

There is no E1W-B certificate dispatch in `fv1d`. Record the U5 binding
in `KERNEL-UNIFY-U5-E1W-B-results.json` and
`KERNEL-UNIFY-U5-E1W-B-bindings.json` and requalify the compiled shared
replay. The historical `E1W-B-results.json` and
`KERNEL-UNIFY-U3-E1W-B-results.json` remain byte-identical.
Retain the existing replay targets and
benchmark sources. A dedicated paired workflow may build these targets
from the baseline and replacement revisions, preserving the existing
Integration and E1W-B workflows and build registrations.

## Recurrence and compatibility

1. State the radius step over related state spaces and distances, with a
   qualified transition, previous radius `r`, norm conversion factor
   `B`, stability factor `L` and defect bound `δ`. Require nonnegative
   factors, the norm comparison, the model-supplied domain witness and
   the triangle bound at the successor. Prove that the new distance is
   bounded by an outward upper bound for `L * B * r + δ`. The caller
   supplies the norm and stability evidence. In this binding the norm
   is fixed, `B = L = 1`, and the exact rational sum is its own outward
   upper bound.
2. Instantiate over the existing decoded binary64 centers, the real
   Burgers reference, its checked product boxes and the stage contraction
   witnesses. Exact rational execution of the shared step identifies the
   center image and its exact local defect by the existing cast theorems.
   Use unweighted L¹ inside the scan and the accepted fixed positive
   width for the reported weighted radius, weighted local defect and
   per-cell consequence. The reported radius remains the exact
   dx-weighted L¹ value at every prefix, with identical normalized
   rational output. Keep all intermediate SSPRK3 guard applications
   and their first-failure order.
3. Prove equality of the complete dependent result against `check`,
   including the first rejection and its index. Preserve resource,
   shape, finite decoding, coefficient and ordered stage-word checks,
   endpoint and CFL caps, contraction checks and weighted error-budget
   order. Keep the already accepted pure FE and SSPRK3 slot and rational
   step equality statements.
4. Bind exact predecessors and successors in the U5 E1W-B ledger. Carry
   the U3 and U4 historical checks through their original blobs, verify
   the exact live successors of `RestartChecker.lean` and
   `RestartSoundness.lean`, and check the permitted import, recurrence
   use, delegation and proof scope. Preserve the accepted types and
   existing E1I-B and E1I-M successor checks.

## Acceptance checks

- Rebuild the proposal-base and candidate executables on one runner
  and replay the pinned oracle. Compare the whole normalized result,
  including the two short signed and mixed traces, all FE and five
  SSPRK3 stage words, and the exact rational defects and prefix bounds.
  Preserve the original negative controls, including rough contraction
  and over-cap failure at prefix 1, decoder, coefficient and word
  failures, and the radius-sensitive second FE stage rejection.
- Complete the four 1,000-step qualification traces on 64 cells using
  the sine and square fixtures, FE and SSPRK3, planning CFL 0.5 and
  weighted budget `2^-38`. Compare all 4,000 prefixes and enforce
  strictly less than 60 seconds of checker time on each candidate row.
  Time the two compiled sources on identical records and record
  candidate-to-baseline ratios with the inherited absolute timing gate.
- Archive normalized results and exact prefix and word evidence with
  the frozen scope, source trees, dependencies, fixture, executable and
  toolchain digests, and runner context. Bind the new recurrence and
  soundness statements, preserve the inherited pretty and raw types
  and require Integration, Documentation, the paired qualification and
  independent review on the exact candidate revision.
