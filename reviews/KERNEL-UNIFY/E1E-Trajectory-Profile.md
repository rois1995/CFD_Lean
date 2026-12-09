# E1E trajectory checker profile

[Run 48261692560](https://github.com/rois1995/CFD_Lean/actions/runs/48261692560) profiled
[benchmark commit 5284460](https://github.com/rois1995/CFD_Lean/tree/5284460cfca40e08fa83f0c2991b245098e1fbf1)
against production revision `e9a9722259a5741fc3997c0d9712244f2e96b534`. GitHub uploaded
[`e1e-trajectory-profile`](https://github.com/rois1995/CFD_Lean/actions/runs/48261692560/artifacts/16264111521)
with digest `sha256:448b41af16f259778d171529d0133974833ee20df127e741e48a27cb8f300c92`.
The artifact records the fixture and executable digests, runner, toolchain, raw samples,
complete outcomes, and per-prefix observations. Reproduce the run with the
[`euler-profile` job commands at the benchmark commit](https://github.com/rois1995/CFD_Lean/blob/5284460cfca40e08fa83f0c2991b245098e1fbf1/.github/workflows/certificate-replay.yml)
and the [frozen U4 fixture](../../evidence/E1/u4-helpers-e1e-native-replay.json).

Both checkers matched the frozen full results, including the first width-budget rejection
at prefix 19 for FE and prefix 11 for SSPRK3. Both diagnostic profiles matched the
complete checker on all eight rows. The complete times below are medians of two
uninstrumented samples run in opposite orders after warm-up. The phase columns sum
one separately instrumented pass per checker, through the last consumed prefix.
Setup and summary list materialization have their own timers. Phase totals can differ
from complete checker time because instrumentation changes allocation and adds timers.

Times are in milliseconds. Phase pairs show production / shared.

| Mode | Case | Prefixes | Complete production | Complete shared | Ratio | Decode | Native successor | Compare words | Enclose | Summary + budgets | Setup | Materialize |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- | --- | --- | --- | --- | --- |
| native | fe-16-8 | 8 | 345.174 | 308.595 | 0.894× | 0.655 / 0.638 | 0.473 / 1.480 | 0.012 / 0.012 | 341.891 / 303.606 | 2.548 / 2.562 | 0.248 / 0.245 | 0.001 / 0.000 |
| native | fe-64-16 | 16 | 2804.312 | 2553.687 | 0.911× | 4.930 / 4.917 | 3.700 / 11.323 | 0.081 / 0.079 | 2748.123 / 2457.120 | 19.842 / 19.875 | 0.989 / 0.995 | 0.000 / 0.000 |
| native | fe-16-24 | 19 | 836.676 | 751.368 | 0.898× | 1.566 / 1.537 | 1.175 / 3.546 | 0.029 / 0.029 | 840.170 / 734.634 | 6.076 / 6.068 | 0.246 / 0.244 | 0.002 / 0.002 |
| native | ssprk3-16-8 | 8 | 1370.235 | 2065.283 | 1.507× | 0.626 / 0.627 | 337.347 / 1108.179 | 0.022 / 0.014 | 1041.515 / 931.041 | 2.481 / 2.482 | 0.246 / 0.240 | 0.000 / 0.000 |
| native | ssprk3-64-16 | 16 | 11213.321 | 17071.698 | 1.522× | 4.907 / 4.876 | 2694.222 / 8965.588 | 0.085 / 0.091 | 8536.630 / 7513.605 | 19.713 / 19.877 | 1.007 / 0.992 | 0.001 / 0.000 |
| native | ssprk3-16-24 | 11 | 1886.260 | 2874.332 | 1.524× | 0.854 / 0.870 | 465.417 / 1531.699 | 0.019 / 0.019 | 1419.918 / 1281.985 | 3.433 / 3.461 | 0.241 / 0.255 | 0.001 / 0.001 |
| evaluator | fe-16-8 | 8 | 478.083 | 460.374 | 0.963× | 1.046 / 1.018 | 9.174 / 24.553 | 0.522 / 0.519 | 468.027 / 429.075 | 3.414 / 3.384 | 0.407 / 0.394 | 0.002 / 0.001 |
| evaluator | ssprk3-16-8 | 8 | 8949.150 | 21832.781 | 2.440× | 1.103 / 1.118 | 7481.224 / 20438.788 | 0.606 / 0.688 | 1410.980 / 1341.923 | 3.462 / 3.549 | 0.421 / 0.414 | 0.002 / 0.002 |

## Disposition

Native FE passes the 1.2× threshold on all three traces. All three native SSPRK3
traces exceed it. The evaluator rows are diagnostic because the production driver
runs a compiled native checker.

On the native SSPRK3 rows the shared path spends 3.29–3.33× as long recomputing
the Float successor and 0.88–0.90× as long propagating the audited enclosure.
Decode, word comparison, and exact summary checks show no comparable slowdown.
Both Float implementations pass function-valued Euler states between stages.
The audited path already materializes each component through `storeEuler`.
The next experiment applies the same materialization to the shared native schedule
and tests whether it removes the observed cost. The phase timings establish where
the extra work occurs. A controlled implementation comparison is needed to
quantify the effect of materialization.

Production retains `checkEuler`. Any candidate must preserve the whole-result
equality, pass the accepted controls and meet the 1.2× native gate on each of
the six traces before production dispatch can change.
