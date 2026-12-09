# U4 · Paired E1E checker cost

**Disposition.** Keep the E1E cost follow-up open. The three U4 native
SSPRK3 rows exceed the 1.2× shared-to-legacy checker target. All three native
FE rows meet it. The paired replay preserves the accepted numerical
observations and rejection outcomes. This records the measurement without
changing checker dispatch, certificate scope or arithmetic.
[U4 acceptance check 4](../../specifications/KERNEL-UNIFY-U4-proposal.md#acceptance-checks)

## Provenance and checks

The hosted Linux x86_64 runner used AMD EPYC 9V74, image `ubuntu26` version
`20261129.15.1`, and Lean 4.36.0. The run checked out benchmark candidate
`88095789bcaf0840549e05d6e3747b881640efdf` and built both accepted source
revisions on that runner with the same toolchain and Mathlib dependencies.

| Revision | Source SHA | Benchmark executable SHA-256 |
| --- | --- | --- |
| U3 | `4ab4629714b832fe3f39cbb49ad2abc9afa6e7aa` | `7bf3bf5901f0511c531404da81bef656b9bb7da9d166e7940e4f78d4c0880715` |
| U4 | `5340ad15fff35d94e37c23a40b3319e0590c653e` | `9737446a74bcd3237be1705aeaa74b0bdafc178f25010d0bed29ab1976bcb077` |

The [harness](../../benchmarks/U4EulerCost.lean) reads the same six archived
qualification traces in both worktrees. It times the first plain Float
step, one audited `Eval 80` FE stage and the complete audited first step,
and then the full checker on the recorded trajectory. It also times the
audit of the first input alone. Each pair warms up once before two timed
samples in opposite execution orders. Tables show the median of those two
samples for each branch. The first-step observations include materialization
of the Float words or interval endpoints. The checker comparison requires
identical bounds for accepted cases and the same reason and prefix for
rejections, including width-budget stops at prefix 19 for FE and 11 for
SSPRK3. The four reports agree on Float words, interval endpoints, and the
full-checker result for each common case.
[Input archive](../../evidence/E1/u4-helpers-e1e-native-replay.json) ·
[Hosted run](https://github.com/rois1995/CFD_Lean/actions/runs/47976815893) ·
[Raw samples and environment](https://github.com/rois1995/CFD_Lean/actions/runs/47976815893/artifacts/16131323284)

## Native checker

Times are seconds. The target applies to the complete checker.

| Case | U3 legacy / shared | U3 ratio | U4 legacy / shared | U4 ratio | U4 meets 1.2× |
| --- | ---: | ---: | ---: | ---: | --- |
| FE 16 × 8 | 0.265 / 0.400 | 1.512× | 0.259 / 0.231 | 0.894× | Yes |
| FE 64 × 16 | 2.160 / 3.186 | 1.475× | 2.180 / 1.941 | 0.890× | Yes |
| FE 16 × 24 | 0.642 / 0.947 | 1.475× | 0.638 / 0.568 | 0.890× | Yes |
| SSPRK3 16 × 8 | 1.059 / 5.390 | 5.088× | 1.055 / 1.626 | 1.542× | No |
| SSPRK3 64 × 16 | 8.830 / 44.778 | 5.071× | 8.751 / 13.379 | 1.529× | No |
| SSPRK3 16 × 24 | 1.464 / 7.481 | 5.111× | 1.448 / 2.249 | 1.553× | No |

## First-step measurements

The three ratios in each revision column are shared divided by legacy, in
the order Float step, audited `Eval 80` FE stage, audited `Eval 80` full step.
The audit-only column reports elapsed milliseconds to audit the first
input, once, at each revision.

| Mode | Case | U3 phase ratios | U4 phase ratios | Audit only U3 / U4 (ms) |
| --- | --- | ---: | ---: | ---: |
| native | FE 16 × 8 | 4.992× / 1.474× / 1.469× | 3.246× / 0.888× / 0.875× | 0.672 / 0.651 |
| native | FE 64 × 16 | 5.123× / 1.497× / 1.468× | 3.215× / 0.884× / 0.893× | 2.838 / 2.705 |
| native | FE 16 × 24 | 4.938× / 1.486× / 1.497× | 3.145× / 0.885× / 0.902× | 0.682 / 0.661 |
| native | SSPRK3 16 × 8 | 15.410× / 1.478× / 1.456× | 3.317× / 0.887× / 0.903× | 0.666 / 0.644 |
| native | SSPRK3 64 × 16 | 15.401× / 1.455× / 1.433× | 3.322× / 0.844× / 0.885× | 2.891 / 2.767 |
| native | SSPRK3 16 × 24 | 15.561× / 1.488× / 1.460× | 3.292× / 0.887× / 0.895× | 0.656 / 0.655 |
| evaluator | FE 16 × 8 | 4.251× / 1.573× / 1.561× | 2.814× / 0.928× / 0.940× | 1.043 / 0.970 |
| evaluator | SSPRK3 16 × 8 | 12.247× / 1.561× / 1.532× | 2.843× / 0.935× / 0.938× | 1.059 / 1.007 |

## Evaluator checker

These two representative cases use the same inputs as the native rows
above. Times are seconds.

| Case | U3 legacy / shared | U3 ratio | U4 legacy / shared | U4 ratio |
| --- | ---: | ---: | ---: | ---: |
| FE 16 × 8 | 0.372 / 0.589 | 1.582× | 0.353 / 0.343 | 0.970× |
| SSPRK3 16 × 8 | 7.422 / 79.155 | 10.665× | 7.162 / 18.478 | 2.580× |

## E1W-B reference timings

These are the four 1,000-step paired checker measurements from the accepted
U4 helpers' Burgers replay. They use a separate hosted run and a different
checker workload. Times are seconds.

| Case | Legacy | Shared | Shared / legacy |
| --- | ---: | ---: | ---: |
| sine-fe | 3.343 | 3.019 | 0.903× |
| sine-ssprk3 | 13.942 | 11.857 | 0.850× |
| square-fe | 3.317 | 2.996 | 0.903× |
| square-ssprk3 | 13.994 | 12.177 | 0.870× |

[Accepted E1W-B measurements](../../evidence/E1/u4-helpers-e1w-b-native-replay.json)

## Interpretation

On this runner, native shared SSPRK3 checker cost fell from roughly 5.1×
in U3 to 1.53–1.55× in U4. The representative evaluator case also showed
SSPRK3 overhead, at 2.58× in U4. In U4 the isolated audited first step is
faster on the shared path in all measured cases, while the timed Float
schedule and complete SSPRK3 checker still take longer. The Float timings
make native word recomputation a candidate for further investigation.
Attribution needs a breakdown of the full checker, which validates words
and propagates enclosures through the trajectory beyond the isolated
first input.

The accepted U3 and U4 kernel inventories contain indexed FE specializations
under `sharedEulerStage`. This confirms generated compiler paths in both
revisions. Attributing the U3-to-U4 improvement to the compiler
substitution would require a controlled comparison with and without that
substitution or a runtime trace.
[U3 inventory](https://github.com/rois1995/CFD_Lean/blob/4ab4629714b832fe3f39cbb49ad2abc9afa6e7aa/evidence/kernel-inventory.log) ·
[U4 inventory](https://github.com/rois1995/CFD_Lean/blob/32d9d500c99799779bdda2ac1c213f6cfe51c77e/evidence/kernel-inventory.log)

The raw samples artifact has SHA-256
`eb922e00692c555b259ffaf4449060f04692b9de3f2f2dc6a10fa5db039412f5`. [Archived workflow commands](https://github.com/rois1995/CFD_Lean/blob/d71f4cb950ea04fa178087ac6481e6473d2d7167/.github/workflows/u4-e1e-cost.yml).
