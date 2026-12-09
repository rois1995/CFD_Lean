# E1E compiled stage materialization

The [paired CI job](https://github.com/rois1995/CFD_Lean/actions/runs/48276398332/job/148207214552)
compared the frozen production revision `e9a9722259a5741fc3997c0d9712244f2e96b534`
with candidate `4c87766f0477c23566c74cc00bf46c329638fe26`. It compiled both
executables on the same Intel Xeon 6975P-C runner with Lean 4.36.0 and took
two warmed native samples in opposite orders. The
[`e1e-paired-checker-cost` artifact](https://github.com/rois1995/CFD_Lean/actions/runs/48276398332/artifacts/16270429731)
records the toolchain, fixture and executable digests, raw samples, and complete results.
Its GitHub digest is `sha256:7db29a9931a48dbad2e607b675a0c5ca2aea14c2d9976be3bdda50139c3a0961`.
To reproduce the measurement, follow the
[`euler-cost` job commands at the candidate revision](https://github.com/rois1995/CFD_Lean/blob/4c87766f0477c23566c74cc00bf46c329638fe26/.github/workflows/certificate-replay.yml)
with the [frozen fixture](../../evidence/E1/u4-helpers-e1e-native-replay.json).

| Native trace | Production median (ms) | Candidate median (ms) | Candidate / production | Outcome |
| --- | ---: | ---: | ---: | --- |
| FE 16 × 8 | 237.64 | 211.83 | 0.891× | Accepted |
| FE 64 × 16 | 1970.04 | 1730.57 | 0.878× | Accepted |
| FE 16 × 24 | 574.38 | 515.32 | 0.897× | Width budget at prefix 19 |
| SSPRK3 16 × 8 | 975.07 | 665.76 | 0.683× | Accepted |
| SSPRK3 64 × 16 | 7942.88 | 5346.12 | 0.673× | Accepted |
| SSPRK3 16 × 24 | 1323.83 | 914.69 | 0.691× | Width budget at prefix 11 |

All six ratios pass the 1.2× threshold. Both executables matched the complete
frozen result on every row. The two diagnostic evaluator ratios were 0.945×
for FE and 0.173× for SSPRK3 on the 16 × 8 traces. The evaluator compared
both routes in the candidate checkout.

The [pre-change profile](E1E-Trajectory-Profile.md) located the SSPRK3
slowdown in native successor recomputation. The compiled specialization
materializes the three component values after each shared FE or blend
action and proves the stored schedule equal to the original schedule.
Both use the same tableau and indexed FE kernel. Production dispatch
continues to use the frozen checker until the separately reviewed rebind.
