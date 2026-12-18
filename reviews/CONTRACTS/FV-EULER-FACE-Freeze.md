# F7 independent contract freeze

The independent reviewer used `claude-poli` with Claude Opus 5.5,
medium effort and read-only plan mode. The wrapper exited 0 and the
reviewer gave **FREEZE** with no mandatory findings. The unchanged
review JSON and digest are in the private progress record.

| Binding | Exact revision |
| --- | --- |
| Base B | `7a2d615d07cfe7fc27af63d0b5497e696cf0f5b7` |
| Proposal H | `2928f678aeb9c54b12457265744c71cf2cee19de` |
| Proposal tree T | `3fc607237dbfc23370bc3f5855c0dc6b6dd998e1` |
| Proposal PR | [#405](https://github.com/rois1995/CFD_Lean/pull/405) |

Both principles and capability/mesh checks passed. The freeze approves
reuse of `Physics.guarded`, `Prepared`, the existing Rusanov transfer,
first-order traces, scatter, cell rates and FE/SSPRK3 tableaux. The
optional face check cannot set a solver speed. The approved native-pin
amendment permits the two entry-point edits and retains the shared
driver, case readers and Lake targets. An exact-source successor audit
and cumulative implementation review are still required.

The reviewer addressed all previous mandatory findings and checked all
44 proposed rows. The heavy greedy row needs a native cost measurement
under the fixed cap. The freeze covers the scope, hypotheses and
acceptance plan and gives no acceptance to execution evidence.

[Contract](../../specifications/CONTRACTS-FV-EULER-FACE-proposal.md) ·
[Native pins](../../specifications/CONTRACTS-FV-EULER-FACE-native-pins-proposal.md).
