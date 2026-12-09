# E1E stage materialization qualification

The [independent review](https://github.com/rois1995/CFD_Lean/pull/220#issuecomment-7550488705)
approved candidate `cfc31ed95a1fb111c4de6217f26e3ff10f08f34f` under the
[frozen follow-up](../../specifications/E1E-shared-checker-production-proposal.md).
[PR #220](https://github.com/rois1995/CFD_Lean/pull/220) merged as
`56ac2b3f0d6d672698c7dfcc4c18ff32823db7b6`.

| Check | Evidence at the reviewed head |
| --- | --- |
| Source and theorem scope | The specialization is the sole Lean insertion. `sharedEulerStep_compiled` uses `storeEuler_eq`. The adapter, checker, and soundness theorem types and frozen raw types were preserved. |
| Compiled replay and driver controls | [Integration 48288562860](https://github.com/rois1995/CFD_Lean/actions/runs/48288562860) verified the frozen controls, source pins, and committed evidence. |
| Same-runner performance | [Certificate replay 48288562664](https://github.com/rois1995/CFD_Lean/actions/runs/48288562664) measured FE at 0.878–0.891× and SSPRK3 at 0.679–0.693× of frozen production. All six full outcomes matched, including width-budget stops at prefixes 19 and 11. |
| Reproduction and documentation | [Exact-head artifact](https://github.com/rois1995/CFD_Lean/actions/runs/48288562664/artifacts/16277575325) has digest `sha256:dc5151e6f39c536c82006e91ba874fd1be96d5cb42bbad05c6145cee04211d66`. The [profiling report](E1E-Stage-Materialization.md) records the first qualifying run, and [Documentation CI](https://github.com/rois1995/CFD_Lean/actions/runs/48288562651) passed on the reviewed head. |

This record qualifies the optimized shared checker. The production rebind is
reviewed separately against the still-frozen `fv1d` scope and capacity guards.
