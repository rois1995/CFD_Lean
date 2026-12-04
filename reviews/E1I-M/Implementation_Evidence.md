# E1I-M implementation evidence

The [hosted replay](https://github.com/rois1995/CFD_Lean/actions/runs/47329766102) passed the
compiled and independent signed trajectories, all 25 native case runs with paired certificate
flags, and the legacy E1 and E1S payload comparison. The legacy comparison substituted the
claimed build revision and executable SHA-256. The axiom audit and the regenerated-evidence
artifact record eight new bindings and preserve all 797 inherited theorem types.

## Empirical resource-ceiling measurement

The fixture repeats `1 + (i % 64)/128` on a uniform grid with width `2^-12` and uses a fixed
timestep of `2^-28`. The two rational budgets are each `2^-40`. Both width and arithmetic
discrepancy bounds are measured in cell-value units.

| Limiter and integrator | Cells | Steps | Precision | Outcome | First maximum width | Largest width | Largest discrepancy bound | Checker seconds |
| --- | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| Van Albada SSPRK3 | 4096 | 64 | 80 | accepted | `8·2^-80` | `472·2^-80` | `12100555601·2^-80` | 584.361461 |

The measurement used the CI merge revision `006169d2f200164956b05b522259757e7aea36d4` of
implementation revision `a5012f56506920e41a4060114aabf6ca036df4e2`. The replay executable
SHA-256 was `5d29bf17e524af894822a73e6d93782aef7b4702aaa7924ffb8e93d48c3b6d3e`.
The GitHub-hosted runner reported `Linux x86_64` and image `ubuntu-26.04`, version
`20261122.9.1`. Lean v4.36.0 reported toolchain commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

The independent periodic 64-cell tile replay produced the same first width, largest width,
and largest bound. These values, the timing, and the accepted horizon are empirical for
this fixture. Reproduce the measurement with the opt-in replay mode.

```sh
lake build --wfail e1IntervalLimiterReplay
lean --version
git rev-parse HEAD
uname -sm
sha256sum .lake/build/bin/e1IntervalLimiterReplay
.lake/build/bin/e1IntervalLimiterReplay --measure
```

[Independent scope freeze](Contract_Freeze.md) · [Proof and replay map](../../references/E1I-M.md)
