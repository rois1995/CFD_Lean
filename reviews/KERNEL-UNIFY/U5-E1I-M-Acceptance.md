# U5 E1I-M audited limiter implementation acceptance

The [independent freeze](https://github.com/rois1995/CFD_Lean/pull/204#issuecomment-7513986341)
approved the [E1I-M pin amendment](../../specifications/KERNEL-UNIFY-U5-E1I-M-pin-amendment.md)
at `0b35dd61eaf84fffd463ef58b12e2ade50c9b0ab`. The
[independent implementation review](https://github.com/rois1995/CFD_Lean/pull/205#issuecomment-7518445525)
approved `4a76b57d3d29692789b4f513916da0029c19b48e` with no blocking items.
[Integration](https://github.com/rois1995/CFD_Lean/actions/runs/48055479337),
[Documentation](https://github.com/rois1995/CFD_Lean/actions/runs/48055479266),
[FP build](https://github.com/rois1995/CFD_Lean/actions/runs/48055479321) and the
[paired replay](https://github.com/rois1995/CFD_Lean/actions/runs/48055479504)
passed on that head. GitHub merged [PR #205](https://github.com/rois1995/CFD_Lean/pull/205)
into `develop` at `f8f7beb8574a77d9a3e15967ef4fce5bd637b160`.

## Amendment acceptance checks

| Check | Evidence at the approved head |
| --- | --- |
| Native and oracle controls | The [paired replay](../../evidence/E1/u5-e1i-m-paired-replay.json) matches the 18 signed controls for all six limiters and three schedules, with ordered words and interval summaries. The reduced Van Albada SSPRK3 control, plateau, constant, guard-transition, underflow, tampered-word and undefined-division controls pass. The second FE audit rejects after the first FE enclosure succeeds. |
| Case-only driver | The rebuilt proposal-base driver and the candidate produce the same 25 certificate payloads after verifying each build's provenance. The replay retains 19 accepted cases with oracle per-prefix bounds, two plateau rejections at prefix 2 and four scope dispositions. Integration passes the original flag, schema, provenance and legacy certificate controls. |
| Same-runner cost | The 4,096-cell, 64-step Van Albada SSPRK3 fixture at precision 80 produces 65 identical summaries and equivalent native words. The candidate took 449.066 s, the pinned production checker took 764.552 s and the U3 shared checker took 436.095 s. The ratio to production is 0.587× and satisfies the 1.2× gate. The observed ratio to the U3 shared checker is 1.030×. |
| Revision, runner and theorem pins | The [ledger](../../specifications/KERNEL-UNIFY-U5-E1I-M-bindings.json) fixes the approved scope, source, successor digests and replay. The [result map](../../specifications/KERNEL-UNIFY-U5-E1I-M-results.json) binds nine checked declarations under KU5-L, KU5-D and KU5-P. All 934 inherited pretty and raw types match, and final CI and independent review passed. |

The [bound source run](https://github.com/rois1995/CFD_Lean/actions/runs/48041127381)
compiled `987c29d0bb996e4370bc5dc51586a0670e75c000` (tree `2c3ec5b76a0d130d2f2f8ac623ea4056786a1874`)
alongside the original production and shared checkers at
`dc4dabeff4aebe1ffc4d631cb1feffcc0abcd548` (tree `ede45cfb75251e8a518ea39d6ec21ffc34046ebb`). Its
report records the pinned toolchain, fixture and executable digests and
Linux x86_64 runner image `20261129.15.1`. The downloaded and committed
replay JSON have SHA-256 `149b20f278d96641c3fb0d8d3f5c67228b76f43d985304fd89e7f4c76686f561`. GitHub reports SHA-256
`5f1f89d7ff71fe0b2de825c47d1c4d9ea90a01fa7259ee0736598b6f494426e2`
for the uploaded artifact archive.

## Implementation dispositions

- `FVMain.lean` imports the direct checker and changes the single
  `intervalEvidence` call within the existing capacity guard from
  `checkMuscl` to `checkDirectMuscl`. Whole-result equality preserves
  ordered summaries, rejection reasons and the first failing prefix.
  The legacy checker remains the reference for proofs and replay.
- `BurgersIntervalRelation.lean` generalizes the shared reconstruction proof
  for both the first-order and MUSCL bindings. The private
  `periodicBurgers_related` and `firstOrderTrace` are superseded by
  `periodicBurgersReconstruction_related`. The E1I-B
  `uniformBurgersFirstOrder_related` and `uniformBurgersSSPRK3_related`
  keep their accepted types and bindings, as do the direct Burgers
  adapter and checker declarations.
- The paired replay and timing run in the dedicated
  [E1I-M workflow](../../.github/workflows/u5-e1im-replay.yml).
  This implements the replay addition while preserving the previous
  byte pin of `lean-verification.yml`. The reviewed source evidence is
  bound to run `48041127381`, and the rerun on the approved head passed
  in `48055479504`.

The [U5 sequence](../../specifications/KERNEL-UNIFY-U5-proposal.md#accepted-checker-migration-inventory)
continues with the E1W-B amendment, the restart driver and the shadow
tranche. General scatter and mass-solve instance coverage remains on the
generic interval qualification track. The carried reference call-site
fence and structural edit checks remain open, alongside the separate
[E1E SSPRK3 cost follow-up](U4-Acceptance.md#open-e1e-ssprk3-cost-item).
