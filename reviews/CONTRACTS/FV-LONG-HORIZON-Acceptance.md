# F6 long-horizon replay acceptance

The independent cumulative review of [PR #385](https://github.com/rois1995/CFD_Lean/pull/385) returned ACCEPT with no open mandatory findings. The review used Claude Opus 5.5 at medium effort in a fresh read-only session. The full report and digest remain in the private review register.

| Identity | Value |
| --- | --- |
| Base | `5bcdcfdd5796062bbc7439851eb4c9972401ee3e` |
| Reviewed head | `91914556d35160c36ab9fbd81b98fec8cec5ba56` |
| Reviewed tree | `edca1ca743d902021eeb86d3374456118b51c2ff` |
| GitHub test merge | `f54d65362db8d7bf88648e052d97a2ed5ca46a79` |

The review covers all seven claims in the frozen result map and all associated executable routes. It checked the continuous exact arithmetic reference, both minimum horizons and the discriminating controls. The isolated production build verified 1,000 nonconstant Burgers MUSCL steps at `125/32` and 100 nonconstant Euler steps at `25/128`. The earliest recorded forward visit for that Burgers run retains MUSCL transfers. The Euler benchmark captures the analytic shock's comparison data at physical time `1/4`. Its boundary validity remains pending and the driver reports no PDE error estimate.

- [Installed matrix and comparator](https://github.com/rois1995/CFD_Lean/actions/runs/49677829785)
- [Historical baselines](https://github.com/rois1995/CFD_Lean/actions/runs/49677829818)
- [Integration verification](https://github.com/rois1995/CFD_Lean/actions/runs/49677829996)
- [Scientific scope and replay evidence](../../references/F6-native-replay.md)
