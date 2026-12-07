# U3 E1I-M audited limiter interval binding implementation acceptance

The [independent freeze](https://github.com/rois1995/CFD_Lean/pull/181#issuecomment-7466786547)
approved the amendment at `fee6bbd1bbf7e069373b324327f371873e57c6bb`.
The [independent implementation review](https://github.com/rois1995/CFD_Lean/pull/182#issuecomment-7468001839)
approved `69848ecd81b149b67b1447ec8a10ec4cf757cc6e` with no blocking items.
[Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/47719577114),
[Documentation CI](https://github.com/rois1995/CFD_Lean/actions/runs/47719577045) and the
[FP build](https://github.com/rois1995/CFD_Lean/actions/runs/47719577041) passed on that head.
GitHub merged it into `develop` at `04a80bddf3cfda73d291276a8e369525bfd77055`.

## Bound theorems and executable evidence

The [result map](../../specifications/KERNEL-UNIFY-U3-E1I-M-results.json) binds
`sharedAuditedStep_eq`, `sharedAuditedStep_fits` and `checkSharedMuscl_sound` in
`CFDLean.Exec.E1.Interval`. The complete audited result retains the first failing audit.
The enclosure and checker soundness proofs transport the original stage hypotheses and
per-prefix bounds. The supporting `sharedMusclStep_eq` uses `[∀ n, OfNat σ n]`,
available for `Float`, `Eval p` and ℝ. The audited SSPRK3 proof reuses
`FV.ssprk3Tableau_autonomousM`. Native and interval execution select the existing
indexed assembly via `@[csimp] E1M.sharedLimiterStep_compiled`.

The [binding ledger](../../specifications/KERNEL-UNIFY-U3-E1I-M-bindings.json) fixes the
source revision `4d2b3c4f20338f95d8f5866ff50e7229617aa99b`, 72 dependency digests and
the [replay archive](../../evidence/E1/u3-shared-interval-limiter-native-replay.json).
Integration on the reviewed head reproduced all three executable digests and every
archived observation. The two checkers agreed on 18 native traces against the independent
oracle, seven rejection controls and the undefined-division control. The case-only replay
preserved the driver outcomes for all 25 fixtures. It compared per-prefix bounds for 19
accepted cases, matched the two plateau rejections at prefix 2 and preserved the original
scope reasons for four cases. The legacy certificate comparison passed.

## Empirical cost and remaining sequence

The last archived 4,096-cell, 64-step Van Albada SSPRK3 measurement was run on
4 December 2026 in the [historical Integration job](https://github.com/rois1995/CFD_Lean/actions/runs/47329766102/job/145030118462)
on GitHub-hosted Linux x86_64, image `ubuntu-26.04` version `20261122.9.1`.
The checker took 584.361461 seconds at precision 80 for that fixture. The opt-in
`--measure` replay remains available. The [historical evidence](../E1I-M/Implementation_Evidence.md)
records the command, executable digest and measured bounds.

The [U3 plan](../../specifications/KERNEL-UNIFY-proposal.md#u3-pin-amendments) proceeds
with E1E and E1W-B. E1T retains its independent experiment checkpoint. The U0-A1
implemented-versus-paper record, common autonomous SSPRK3 abbreviation and common
indexed compiler lemma remain open for U4. The exported ℚ instance lemma for
`eulerStepArray_eqGeneric` also remains open.
