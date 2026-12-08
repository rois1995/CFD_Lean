# KERNEL-UNIFY U4 acceptance

The independent review froze the U4 proposal at
`67a55d5a36bafbf8e0e093bad6f763341ea4facc`. The table records the accepted
implementation heads for all U4 deliverables. The acceptance baseline is
`5219c0a6935ebefda73d2227606e3404a9750747`, the `develop` merge of the E1E
measurements PR. Each prerequisite PR passed the required Integration and
Documentation checks on its independently reviewed head.
[U4 freeze review](https://github.com/rois1995/CFD_Lean/pull/190#issuecomment-7495342847) ·
[Frozen scope](../../specifications/KERNEL-UNIFY-U4-proposal.md) ·
[Result map](../../specifications/KERNEL-UNIFY-U4-results.json)

## Acceptance checks

| Check | Disposition | Evidence |
| --- | --- | --- |
| 1 · KU4-D documentation and model extension | The ten-level inventory and contributor instructions were checked against actual U1/U2 entry points. The first 3D kernel PR must use a shared geometry view and provide advection, Burgers and Euler as instances. The reviewer applied that rule to a hypothetical first 3D PR. | [Reviewed `947d231`](https://github.com/rois1995/CFD_Lean/pull/191#issuecomment-7495432212) |
| 2 · KU4-T and KU4-I helpers | The pure SSPRK3 observations retain their five-slot order. Indexed FE array equality holds at every size and preserves the existing compiler substitutions. The exact rational specialization uses `ratScalar`. The approved implementation preserved the consumer statements and effectful callback order. | [Reviewed `32d9d50`](https://github.com/rois1995/CFD_Lean/pull/193#issuecomment-7498930599) · [Helper acceptance](U4-Helpers-Acceptance.md) |
| 3 · Native replay and certificates | U1 and U2 reproduce the native outputs, including the later-stage Burgers CFL stop and its three partial files. All six affected E1 families reproduce their accepted controls. The four E1W-B qualification cases passed at 1,000 steps with the shared checker under the 60-second gate. | [Periodic replay](U4-Periodic-Cleanup-Acceptance.md#replay) · [Fixed replay](U4-Fixed-Wave-Speed-Acceptance.md) · [E1 replays](../../specifications/KERNEL-UNIFY-U4-helpers-bindings.json) |
| 4 · E1E paired cost measurements | The six native U3/U4 pairs and two representative evaluator pairs reproduced Float words, interval endpoints, certificate summaries and rejection outcomes. The report separates phases and includes four E1W-B timing pairs. The measurement is accepted. The SSPRK3 cost follow-up remains open. | [Reviewed `62b9033`](https://github.com/rois1995/CFD_Lean/pull/198#issuecomment-7505342365) · [Paired measurement report](U4-E1E-Paired-Cost.md) · [Final paired-cost CI](https://github.com/rois1995/CFD_Lean/actions/runs/47980134364) |
| 5 · KU4-C removals and retained bodies | Three superseded numerical bodies were removed. Both cleanup tranches preserved the compatibility names, accepted raw types and existing driver bindings. The table below accounts for the complete starting inventory. | [Periodic `9beac5e`](https://github.com/rois1995/CFD_Lean/pull/195#issuecomment-7501368798) · [Fixed `ea4e100`](https://github.com/rois1995/CFD_Lean/pull/197#issuecomment-7503895194) |

## KU4-C disposition

| Starting inventory | Disposition and governing dependency |
| --- | --- |
| `FV1D.lean` | Keep `stepArray` and `face` as §12 references for the uniform and graded refinements, including `FV1D.burgers_refines`, `FV1D.euler_refines` and `FV1D.eulerStep_dispatch`. Keep the model capabilities and state packing because the shared model instances and the Euler endpoint check use them. |
| `PeriodicBurgers.lean` | Remove the local bodies of `ssprk2With` and `ssprk3With`. Their names delegate to the pure tableau. Keep the FE, supplied-factor and rate arithmetic as references for `residual_refine`, `forwardEulerWith_zero`, the U2 transfer equalities and `burgersRadius_eq_legacy`. |
| `Euler2D.lean` and its fixed model adapter | Remove the separate body of `FV.Fixed2D.eulerModel.speed`. The reference flux and the fixed model share `Mesh2D.Euler.waveSpeed`. Keep the independent §12 transfer through `FV1D.face` for `Mesh2D.Euler.flux_refines`, `flux_eqGeneric` and `eulerTransfer_eq_legacy`. |
| Legacy periodic 2D steps in `PeriodicMUSCL.lean` | Keep the advection FE and SSP schedule and scalar blend as the §12 reference used by the U2 equalities and replays. The MD-BURGERS-2D source check pins the module. |
| `FV2Burgers.lean` | Keep the active shared-layer bindings covered by the [U2 driver ledger](../../specifications/KERNEL-UNIFY-U2-driver-pin-bindings.json). They select the shared periodic route. |
| E1 `Kernel.lean` | Keep the pinned §12 `eulerStepArray` and legacy schedule reference. `E1.cast_step` and `E1.checkStep_sound` depend on the accepted reference and the U3 ledgers record its source bytes. |

The retained-body decisions and exact source and replay records are in the
[periodic tranche](U4-Periodic-Cleanup-Acceptance.md#disposition) and
[fixed tranche audit](../../specifications/KERNEL-UNIFY-U4-fixed-wave-speed-proposal.md#1d-and-fixed-2d-inventory-audit).

## Open E1E SSPRK3 cost item

The separate E1E checker-cost follow-up owns the remaining SSPRK3
overhead and supplies its disposition to any U5 E1E adoption proposal.
On the paired runner, U4 native SSPRK3 full-checker ratios were 1.529–1.553×.
Both samples for the 64 × 16 row were above threshold, at 1.523× and 1.535×.
The representative evaluator case was 2.580×. Native FE met the 1.2× target
on all three rows.

Break down one full SSPRK3 trajectory into Float word recomputation,
enclosure propagation and word validation on identical recorded inputs.
Use that breakdown and controlled comparisons to establish the main cost.
Keep `checkEuler` as the production E1E checker in `fv1d`. Switch the
default SSPRK3 checker only after a same-runner replay meets the frozen
≤1.2× target or an independently accepted amendment explicitly records
a performance exception. Preserve the word and rejection controls in
either qualification.
[Paired cost report](U4-E1E-Paired-Cost.md#interpretation) ·
[Production certification call](../../FVMain.lean) ·
[Measured U4 kernel inventory](https://github.com/rois1995/CFD_Lean/blob/5340ad15fff35d94e37c23a40b3319e0590c653e/evidence/kernel-inventory.log)

The next roadmap stage is the scoped U5 generic certificate-engine
proposal and independent freeze. E1T and the E1W-E certificate retain
their separate scope decisions.
[U5 scope](../../specifications/KERNEL-UNIFY-proposal.md#u5-generic-certificate-engine)
