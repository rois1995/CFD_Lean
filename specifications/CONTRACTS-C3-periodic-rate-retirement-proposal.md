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

### Frozen shared Burgers statement

Use the existing namespace and the grid, topology, seam and scalar parameters
of the archived comparison. The following type is frozen with the proposal.
Its compiled raw type digest is recorded once the candidate elaborates.

```lean
theorem burgersRadius_eq_cellRates [LT α] [DecidableLT α]
    (valid : α → Bool) (mode : Mode) (one q : α) (u : Values α (N * N)) :
    let m := Indexed2D.mesh grid topology
    let index := Indexed2D.cellIndex grid topology
    let traces := stageTraces grid topology seam burgersModel
      (reconstruct grid topology seam mode one) u
    let pair := facePair (m := m) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) () traces
    let coefficient : m.Face → α := fun f =>
      let (left, right) := pair f
      Mesh2D.PeriodicBurgers.dissipation (m.area f) left right
    let rates := cellRates (m := m) index Scalar.two coefficient
    (∀ f : Fin (2 * (N * N)),
      let p := pair (.inl f)
      valid p.1 = true ∧ valid p.2 = true) →
    (∀ f : Fin (2 * (N * N)),
      valid (coefficient (.inl f)) = true ∧ ¬ coefficient (.inl f) < 0) →
    (∀ c : Fin (N * N), valid grid.volume[c] = true ∧ 0 < grid.volume[c]) →
    (∀ i : Fin m.cells.size, valid rates[i] = true ∧ ¬ rates[i] < 0) →
    let maximum := maximumCellRate rates
    let speed := q * maximum.1
    burgersRadius grid topology seam valid mode one q u =
      if valid speed then Except.ok (speed, maximum.2) else Except.error maximum.2
```

The four premises correspond to the old trace validity, stage dissipation
validity and non-negativity, positive valid cell volumes, and normalized
cell-rate validity and non-negativity. Volume validity retains the original
expression. In the archived crosswalk, match the traces and coefficients
using the per-face U2 comparisons and the cell slots using the archived
`localRates_eqGeneric` array equality and indexed slot correspondence.
Check the premise translation and result against the original maximum,
including the selected slot. The live proof uses `cellRateMaximum_eq_ok`
on the actual face pair and coefficient.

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
- The old private `localAdvectionRate` is replaced by a proof about
  shared indexed rates. The existing private `localRateIncidenceSum`
  states a mathematical equality for the inlined incidence sum and
  contains no call to the removed definitions. Reuse it behind
  `Indexed2D.incidenceFold_eq`. The two public advection proofs must no
  longer invoke `localRates_eqGeneric`.
- All modified source paths in the map have state `successor`. Before
  any source-pin projection, match SHA-256 of the entire active file to
  the reviewed and tested successor hash, and SHA-256 of the entire
  baseline Git blob to the original hash. Only then substitute the
  complete archived blob for an earlier source-pin comparison. A null
  successor hash allows no substitution. Files marked `unchanged`
  must byte-match the baseline. Preserve the #309 residual archive
  and all original MD and U2 result ledgers.

## Acceptance checks

1. Replay the compiled archived comparators, check all five original
   theorem types and original allowed axioms, and record the actual
   compilation tree. Verify the two unchanged advection types and the
   active Burgers bound in the accepted catalog.
2. Run the existing Lean dependency audit over the active environment,
   driver paths, proof consumers and compiler replacement closure.
   Check exact parent names and name-prefix absence, including
   generated descendants and nested private Lean names. Generated
   equation lemmas that have not yet been materialized are covered by
   absence of their parent definitions. Check private proof consumers
   and the source diff for structural copies of the old folds.
3. Re-run the paired periodic stage replay at the new exact head.
   Compare all 36 input, radius, earliest maximizing cell, timestep and
   output traces by Float bits against the immutable native replay.
   Confirm the 19 U2 baseline comparisons and the later-stage CFL
   rejection. The stage-stop fixture expects step 1, stage 2, exit
   code 2 and no completion manifest. Record the numeric cell slot
   reported by the pinned U2 baseline and require the exact same slot
   and console bytes from the candidate. The historical JSONL records
   the exit, saved files and paired invocation, while the console
   comparison in the replay checks the complete diagnostic. Preserve
   the current indexed benchmark gate and signed Burgers sources.
4. Freeze this proposal and its paired source and theorem map before
   deleting the archived definitions. Record independent review of the
   exact tested implementation before C3 acceptance.
