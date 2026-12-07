# U4 · Periodic Burgers SSP cleanup

**Decision requested.** Freeze the first KU4-C cleanup tranche at
`a4d9f31dfe2f768e917138fddc8eb570189975ae`. Replace the two local SSPRK
schedule bodies in `PeriodicBurgers` with calls to the existing shared
tableau interpreter. Keep their public names and function types.
[U4 freeze](KERNEL-UNIFY-U4-proposal.md#cleanup-inventory-at-the-u4-baseline) ·
[Result map](KERNEL-UNIFY-U4-results.json) ·
[U4 helper acceptance](../reviews/KERNEL-UNIFY/U4-Helpers-Acceptance.md)

## Principles compliance

- Use the existing [pure tableau interpreter](../CFDLean/Exec/FV/Tableau.lean)
  with the same Forward Euler and blend callbacks. Keep the order of the
  Forward Euler calls, the blend coefficients and the left and right
  operands for any `Scalar α`. The time argument is `Unit`, and the
  autonomous callbacks ignore the abscissae.
  [Principles §§10–11 and 17](../roadmap/PRINCIPLES.md#10-time-evolution-is-more-general-than-one-fixed-explicit-step)
- Preserve accepted statement types and the §12 reference arithmetic in the
  spatial kernel. Compare Float observations and full native outputs
  separately from equality in Lean.
  [Principles §§1 and 12](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added) ·
  [Sequencing §14](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode)

## Claims and hypotheses

At any vector length `n` and under the existing `[Scalar α]` assumption,
`CFDLean.Exec.Mesh2D.PeriodicBurgers.ssprk2With` and `ssprk3With`
preserve their result for every supplied `euler : Values α n → Values α n`.
Run `FV.runTableau` with `M := Id`, the respective `ssprk2Tableau` or
`ssprk3Tableau` at `(0 : α)`, a constant Forward Euler action and
`PeriodicMUSCL.blend`. The existing `ssprk2Tableau_autonomous` and
`ssprk3Tableau_autonomous` give the two original expressions:

```lean
blend Scalar.half u Scalar.half (euler (euler u))
blend Scalar.third u Scalar.twoThirds
  (euler (blend Scalar.threeQuarters u Scalar.quarter (euler (euler u))))
```

This applies to both the ordinary reconstruction and the supplied-factor
path. The Lean equality uses the existing executable coefficients and
imposes no model or mesh assumptions beyond those of the original callers.

## Executable crosswalk and pins

| Authorized source | Baseline SHA-256 | Allowed change |
| --- | --- | --- |
| [PeriodicBurgers.lean](../CFDLean/Exec/PeriodicBurgers.lean) | `2b2c69150d0244038d6a94f392230f0638e27afc1af764d1601dac7fcc8a5456` | Add the `FV.Tableau` import and replace the two SSP schedule bodies. |
| [PeriodicBurgersRefinement.lean](../CFDLean/Exec/PeriodicBurgersRefinement.lean) | `19977ce880bc51e2fe8d25a60ab2060feb5b85d1915bd6889e7f71a98b8b2c49` | In the `ssprk2_refine` and `ssprk3_refine` proofs, expose the corresponding pure tableau equality before using the existing readout lemmas. |

The accepted raw types name the retained symbols in
`PeriodicBurgers.sspWith_zero`, `FV.Periodic2D.burgersSSPRK2With_eqGeneric`
and `burgersSSPRK3With_eqGeneric`. Keep these statements and the ordinary
Burgers and advection SSP refinement statements verbatim. Check the existing
`advection_ssprk2_eq` and `advection_ssprk3_eq` proofs after the change.
The new import depends on the shared tableau independently of either driver.

The [U2 driver ledger](KERNEL-UNIFY-U2-driver-pin-bindings.json) pins
`FV2Main.lean` and `FV2Burgers.lean` in the active tree, as well as archived
versions used for comparison. The table above authorizes neither driver
file. Keep the historical ledger, its archived data, and the pinned
`PeriodicMUSCL.lean`, `PeriodicMUSCLRefinement.lean`, `FixedMesh.lean` and
U1 driver sources verified by the MD-BURGERS-2D source check. Keep
`Periodic2DCompatibility.lean` and the existing shared evaluator intact.

| Retained periodic bodies | Reference disposition |
| --- | --- |
| Burgers FE and supplied-factor traces, transfer, scatter and FE | Retain as §12 spatial references for `PeriodicBurgers.residual_refine`, `forwardEulerWith_zero`, `FV.Periodic2D.advance_eqGeneric` and `burgersTransfersWith_eqGeneric`. |
| Advection FE and SSP schedule and scalar blend in `PeriodicMUSCL` | Retain for the `PeriodicMUSCL.forwardEuler_refine` and SSP refinement statements and U2 equality and replay. The existing blend is also the callback at the legacy array boundary. |
| Burgers rate and speed references | Retain for `Periodic2D.burgersRadius_eq_legacy` and the U2 stage and speed-bit replay. |
| Burgers `ssprk2With` and `ssprk3With` | Remove the local numerical schedules in this tranche. The compatibility definitions remain the names required by the accepted statements. |

The [full KU4-C inventory](KERNEL-UNIFY-U4-proposal.md#cleanup-inventory-at-the-u4-baseline)
still governs 1D and indexed 2D reference dependencies. The E1E performance
investigation follows its own measurement gate, starting with the
[paired U3 and U4 checkers](../reviews/KERNEL-UNIFY/U4-Helpers-Acceptance.md#e1e-timing-follow-up).

## Acceptance checks

1. Freeze this scope with independent review and required CI on the exact
   proposal head. In implementation, require both delegated bodies and a
   removal count of two for this tranche. Review the exact source diff
   against the baseline. Verify existing refinements and raw types, including
   the explicit-factor zero control, and compare the imports and caller list
   of both retained names.
2. Run the independent [periodic Burgers oracle](../benchmarks/ReviewCases/md_burgers_2d_oracle.py)
   and the [rational executable controls](../benchmarks/ReviewCases/PeriodicBurgers.lean)
   for the three modes and supplied-factor stage order. Run the
   [Float stage replay](../benchmarks/FV2DDriverStageReplay.lean) and the frozen
   [U2 complete native replay](../scripts/replay_fv2d_continuity.py). Check all
   stage words and speed words, failure-slot behavior, and the later-stage
   Burgers CFL stop with byte-identical partial outputs. Preserve the existing
   advection and indexed cases in the same replay.
3. Audit the driver bindings against the named retained references and
   ensure that this tranche adds no production caller of the retained legacy
   schedules. Record the reviewed source revisions and hosted replay results
   and require independent implementation acceptance on the exact head.
