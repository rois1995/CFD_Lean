# U5 · E1I-B direct-interval pin amendment proposal

**Decision requested.** Freeze the qualification and rebinding of the accepted
[E1I-B](E1I-B-results.json) checker for periodic uniform first-order Burgers
with Forward Euler and SSPRK3. This is the first direct-interval tranche of
[U5](KERNEL-UNIFY-U5-proposal.md#layer-inclusion-and-checker-contracts), covering
the dyadic witnesses used here and the E1I-B parts of KU5-L, KU5-D and KU5-P.
E1I-M, E1E and E1W-B keep their existing bindings and gates.

## Principles compliance

- Apply [Principles §§1–2 and 11](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof).
  Preserve the inherited statement and assumptions. For the new checker,
  check successful enclosure of the exact trajectory and the bound on its
  distance from the decoded observed native words at every prefix.
- Apply [Principles §§7, 10 and 17](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable).
  Prove the generic layer and tableau laws over the existing FV functions,
  then discharge their premises for the accepted Burgers profile.
- Apply [Principles §§12, 14 and 18](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added).
  Preserve ordered arithmetic and decoding, retain both accepted executable
  controls and replay the compiled paths on the pinned toolchain.

## Baseline and replacement boundary

The proposal base is `8cdd8872dacdf6855c38f09c754e989a4fb19f54`.
Retain E1I-B-1 through E1I-B-4, their 20 declaration types, and the
[U3 acceptance](../reviews/KERNEL-UNIFY/U3-E1I-B-Acceptance.md), [U3 source ledger](KERNEL-UNIFY-U3-E1I-B-bindings.json)
and [U4 successor ledger](KERNEL-UNIFY-U4-helpers-bindings.json).
The frozen oracle, the [U3 replay](../evidence/E1/u3-shared-interval-burgers-native-replay.json),
the [U4 replay](../evidence/E1/u4-helpers-e1i-b-native-replay.json) and their
verifier checks remain part of the control. These are the direct comparison sources at
the proposal base.

| Path | SHA-256 |
| --- | --- |
| `CFDLean/Exec/E1/DyadicInterval.lean` | `17741b8c3fb0e8b3f94f5ed80cedee383cfdd806a84ad1d910b2a9f668f9d4b7` |
| `CFDLean/Exec/E1/IntervalKernel.lean` | `42df3e3eba72b7ffd8aa3d9fa5936dec70fae3e987c2d01bfb321770f9944dc7` |
| `CFDLean/Exec/E1/IntervalTrajectory.lean` | `5cc0c1cfa2d5d5d69ea4595c42cc76d8c588463a3f39a9573538b625d36f996f` |
| `CFDLean/Exec/E1/SharedInterval.lean` | `0e4f6983a72015491ff4d96bd7315822f1a1a21a813724f939117cce3988fd08` |
| `CFDLean/Exec/FV/Kernel.lean` | `43e3677fb6272479c97b49b65ccf7420d2cb03a6517cfa33736257fee0c414e1` |
| `CFDLean/Exec/FV/Mesh.lean` | `5fe4f1150bc59ec3fd3b39dc32022905d225b307a3d4106412c4a9b3ce8f2609` |
| `CFDLean/Exec/FV/Periodic1D.lean` | `b8da5fa3c18a990bda46285c5eb2b29a82b3487873e2d5d02319b44a61f02678` |
| `CFDLean/Exec/FV/IndexedPeriodicFE.lean` | `ee00d7045c146b3bc8e4a503666b9baa7a29d164e465c23efbccc82bf96a0970` |
| `CFDLean/Exec/FV/Tableau.lean` | `0c609a7f04c483bd3965ead4c4c1eae958312c4eabfa02f660ee93422cf2fca8` |
| `benchmarks/E1IntervalReplay.lean` | `90aad88aee51eef2c3abe7e0f094bd4544bf5db0790b6bc940c0a7ba6d64eb35` |
| `benchmarks/E1SharedIntervalReplay.lean` | `1af9ebf3319a96c549eba0f211736971bae3ab6d1677016f8fe9d33260078236` |
| `benchmarks/ReviewCases/e1i_burgers_oracle.py` | `e64a9f9778a00c2ffae51551db9cd84b0f28509075166d1e3b360ecfb5756843` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lake-manifest.json` | `15607fa372b965d83bd80517c694e8dddf7ea9841212572e828ca8814c9f0f06` |

Use the accepted `checkSharedBurgers` and `sharedBurgersAdapter` at the
proposal base as the U3/U4 executable controls. Keep the legacy
`checkBurgers` as the §12 reference for E1I-B-1 through E1I-B-4.

Add the generic proofs alongside the shared FV layers. Put the U5 adapter
and checker in `SharedInterval.lean`, where they can use the existing
`Method.sharedStep` and its indexed compiler equality. Once whole-result
equality is established, make `checkSharedBurgers` and
`sharedBurgersAdapter` delegate to those U5 definitions and remove the
superseded U3 bodies. Keep the U3 names, including
`checkSharedBurgers_sound`, and preserve their accepted raw types. Prove
the inherited equalities and soundness through the U5 binding. Rebind the
E1I-B result map through a U5 source ledger and dedicated compiled replay
target. There is no E1I-B dispatch in `fv1d`, whose dispatcher is outside
this amendment.

The live pin for `SharedInterval.lean` overlaps E1I-B, E1I-M, E1E and
E1W-B. Permit a successor blob for this file only after checking its U4
predecessor and the exact U5 replacement in the new ledger. The permitted
source changes are the U5 definitions and their proofs, the two delegates,
proof updates that preserve types and necessary imports. The shared
step, indexed compiler path, exact reference and other families'
declarations and callers keep their existing bindings. Retain the U3 and
U4 historical blobs, ledgers and replay checks. At implementation review,
pin the new sources and replay target and verify any additive root import
or build registration against the inherited source.

## Inclusion and equivalence

1. Reuse the checked operation witnesses for `Eval p` and `DyadicInterval`.
   State reconstruction and component lift, transfer, scatter, volume
   action and Forward Euler over related inputs to the generic FV layers.
   Relate aligned cells, faces, ordered incidences, model components,
   areas, volumes and exterior values, assuming the arithmetic and model
   witnesses and positive volumes where used. Instantiate with the first-order
   periodic Burgers stencil, positive width, Rusanov speed via the outward
   maximum hull and no exterior faces.
2. Relate the existing labelled tableau evaluations by induction on the
   slot index. Match instruction labels, prior-slot indices and output
   index, and relate the abscissae, timesteps and blend coefficients.
   An FE or blend operation on related operands preserves the relation
   on every successful slot. For `Eval p`, distinguish an enclosure
   relation on successful values from the relation on a result that may
   carry an arithmetic error. Successful collection supplies the actual
   endpoint enclosure. Exercise a late-stage failure with related earlier
   slots and no accepted step.
3. Build the direct adapter from the shared indexed FV step and schedule,
   with the accepted singleton width and timestep conversions and final
   collection. Preserve the same Rusanov and blend operation order and the
   same three FE timesteps within an SSPRK3 step. Reuse `Interval.check`
   for trace validation and prefix budgets. The acceptance path keeps
   the same error collection boundary and traversal order, including
   for invalid sizes and absorbing arithmetic errors.
4. Bind an `AdapterSound` witness for the new enclosure evaluation against
   the shared exact transition using the generic laws. Use the existing
   trajectory soundness theorem to recover the decoded initial enclosure
   and prefix guarantee on successful traces. Prove whole-result equality
   against the accepted U3/U4 behavior over the full checker input,
   including errors. Use the existing U3 equalities to the legacy
   reference and prove the U5 native, exact and interval equalities to
   the same reference. The interval comparison is equality of the
   `Except` result. This proves preservation of the rejection reason and
   first failing prefix independently of the final delegates.

## Acceptance checks

- On the pinned toolchain, run the archived FE and SSPRK3 controls and the
  independent rational oracle against the candidate and the U4 shared
  reference. Build the latter from the pinned proposal base so comparisons
  exercise its original bodies after delegation. Compare native words, both interval endpoints, per-cell and
  weighted L¹ bounds, and the full ordered summaries at every accepted
  prefix. Exercise the accepted near-sonic, plateau, signed-zero,
  width-growth, nonfinite, word-binding, shape, invalid-parameter,
  resource-limit and absorbing-arithmetic-error controls. Include
  primitive zero-boundary and unsupported arithmetic controls applicable
  to the dyadic witnesses used here.
- Repeat the twelve accepted cost traces at 64, 512 and 4,096 cells, at
  precisions 64 and 80 and at the accepted step counts. Compare both
  checkers on the same runner, using the accepted widths, bounds and
  legacy words. Record timing observations using the existing E1I-B
  disposition.
- Record the frozen proposal, replacement source revision and tree,
  dependency, fixture, toolchain and executable digests, and runner
  context. Bind the new checked types, verify the normalized replay,
  preserve inherited raw types and require Integration, Documentation
  and independent acceptance of the exact implementation head.
