# C3 · Retire the duplicate periodic CFL rate reductions

Freeze the retirement of the three historical periodic rate computations at
`cd54b225c11cd9a422bdb587e847c76f85da99f0` (tree
`6b3b4c953aaca780d10b25366e7a365688fb097c`). The
[result map](CONTRACTS-C3-periodic-rate-retirement-results.json) pins the old
API, comparisons and surviving statements. The
[U4 periodic disposition](../reviews/KERNEL-UNIFY/U4-Periodic-Cleanup-Acceptance.md)
kept these computations for the U2 witnesses and native replay. The
[C3 retirement criteria](CONTRACTS-proposal.md#6-legacy-retirement-c3)
allow the retirement once those obligations have qualified successors and
reproducible historical evidence.

## Principles compliance

Apply principles 1, 2, 7 through 12, 14 and 18 of the
[project principles](../roadmap/PRINCIPLES.md). Use
[CellRates](../CFDLean/Exec/FV/CellRates.lean) for the ordered face
accumulation, the twice-volume normalization, and the maximum scan.
Use the existing [indexed mesh](../CFDLean/Exec/FV/Indexed2D.lean),
[reconstruction](../CFDLean/Exec/FV/Reconstruction2D.lean) and
[periodic driver bindings](../FV2Burgers.lean).
The production driver, face speed, arithmetic operations and stage order
are already shared. This tranche removes duplicate reference computations
and rebinds their proof consumers. It adds no arithmetic profile or generic
kernel layer.

## Claims and hypotheses

| Result | Scope |
| --- | --- |
| C3-PER-RATE-ARCHIVE | Archive `PeriodicBurgers.stageDissipations`, `localRates` and `speed`, their generated definitions, and the five old comparisons that mention them. Reproduce the original theorem types and exact signed arithmetic comparisons at the pinned baseline. |
| C3-PER-RATE-ADVECTION | Preserve the exact raw types of `advectionRate_eqGeneric` and `advectionMaximumRate_eqGeneric`. Derive the real directional incidence sum on the generated sheared periodic mesh from the shared accumulation for `2 ≤ N`, with the original spacing and the first maximizing slot. |
| C3-PER-RATE-BURGERS | Bind the existing `burgersRadius` to the shared validated per-face rate and normalized cell maximum. The proof retains trace, coefficient, volume and cell-rate validity, absence of negative rates, ordered ties, final spacing multiplication, and the final finite check at the selected slot. |

`faceRate` and `dissipation` remain shared by the driver. Reconstruction,
transfers, the exact-real residual and update refinements, signed
Burgers claims and the native arithmetic are unchanged.

## Executable crosswalk and pins

- The advection proof can read the shared `cellRates` slot with
  `cellRates_get`, rewrite the common sum with `cellRateSums_eq_fold` and
  `Indexed2D.incidenceFold_eq`, and apply the existing real incidence sum.
  Keep the original geometric rate and maximum conclusions. Any local
  sum needed in the proof denotes the common accumulation or an independent
  mathematical incidence formula.
- For Burgers use `cellRateMaximum_eq_ok` on the actual indexed
  reconstruction and face rate. Instantiate valid states under the
  original hypotheses. Preserve the final scale and error slot.
  The archived U2 result remains independently reproducible at the
  baseline, including its type and proof. The active statement uses
  shared expressions and records its own raw type. Do not copy the
  historical `Fin.foldl` rate or speed implementation into the library
  or a new proof adapter.
- The four superseded catalog comparisons are archived under their
  original U2 result IDs. The fifth comparison, the per-face legacy
  witness, is archived outside the catalog. Keep the two advection
  bindings in U2 with their existing accepted types. Link the new
  Burgers guarantee to its active shared result under the exact
  assumptions; it makes no additional native certificate claim.
- Pin projections of previously frozen source files to both their
  archived bytes and their exact active successors. Preserve the
  #309 residual archive and all original MD and U2 result ledgers.

## Acceptance checks

1. Replay the compiled archived comparators, check all five original
   theorem types and original allowed axioms, and record the actual
   compilation tree. Verify the two unchanged advection types and the
   active Burgers bound in the accepted catalog.
2. Run the existing Lean dependency audit over the active environment,
   driver paths, proof consumers and compiler replacement closure.
   Require absence of all three removed declarations and descendants.
   Check the source diff for structural copies of the old folds.
3. Re-run the paired periodic stage replay at the new exact head.
   Compare all 36 input, radius, earliest maximizing cell, timestep and
   output traces by Float bits against the immutable native replay.
   Confirm the 19 U2 baseline comparisons and the later-stage CFL
   rejection. Preserve the current indexed benchmark gate and signed
   Burgers sources.
4. Freeze this proposal and its paired source and theorem map before
   deleting the archived definitions. Record independent review of the
   exact tested implementation before C3 acceptance.
