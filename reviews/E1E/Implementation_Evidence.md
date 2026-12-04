# E1E hosted implementation evidence

The [Integration CI run](https://github.com/rois1995/CFD_Lean/actions/runs/47371226641/job/145174326348)
built implementation `869cb4d5ad55cf25f900754e906da26743ae7c54` at CI merge revision
`6f0ccbd2f1712d2406f99724eb44df6fef6b2600`. The develop base is `49145dc33c8c0eb490ab1dc7830247561d16566e`,
which includes the E1E freeze merge `a094b415b85afeee56ddd53770933eace73f58aa`.
The reviewed scope amendment is `aff45e8749c0068c22e80e5b5c8e348fff3dad29`.
The kernel and driver revision is `1cc3a42f38a24d7f77d655106a185441ac805ace`.
[Contract freeze](Contract_Freeze.md) · [Proof and replay map](../../references/E1E.md)

## Compiled measurement

The `Replay Euler interval controls and measure qualification horizons` step in the
`Integration checks / Lean verification` job built and ran `e1EulerIntervalReplay --measure`.
It then ran the independent case-manifest checks against the compiled `fv1d`.
The runner reported `Linux x86_64` from `uname -sm`. The toolchain was Lean v4.36.0,
commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release.

| Executable | SHA-256 |
| --- | --- |
| `e1EulerIntervalReplay` | `a23e13327beb05e69194c3896e694028fca07187e10ae69e221f0c8a36207dc1` |
| `fv1d` | `4b69366c312ed2add58fc71abc13fcdf6a1b9722f3e25c3a4b6b871ed8e371a7` |

The density-wave rows use width budget `2^-48`, discrepancy budget `2^-38` and stop
CFL 0.9. The reported width, bound, checker time and rejection prefix are empirical
for these fixtures and this runner. Rejected certificates omit the maxima.

| Method | N | K | p | Planning CFL | Outcome | First width | Max width | Max discrepancy bound | Checker seconds |
| --- | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| FE | 16 | 8 | 80 | 0.01 | accepted | 8.27181e-25 | 1.07533e-23 | 4.00126e-16 | 0.250208 |
| FE | 64 | 16 | 80 | 0.01 | accepted | 1.65436e-24 | 2.56426e-23 | 7.62892e-16 | 2.072746 |
| FE | 16 | 24 | 80 | 0.5 | `width-budget` at prefix 19 | — | — | — | 0.608737 |
| SSPRK3 | 16 | 8 | 80 | 0.01 | accepted | 6.61744e-24 | 5.62483e-23 | 1.33747e-15 | 1.039242 |
| SSPRK3 | 64 | 16 | 80 | 0.01 | accepted | 6.61744e-24 | 1.36485e-22 | 2.50929e-15 | 8.592849 |
| SSPRK3 | 16 | 24 | 80 | 0.5 | `width-budget` at prefix 11 | — | — | — | 1.434822 |

## Hosted controls

- The compiled replay passed the square-root, admissibility, exact trajectory and
  word-binding controls.
- The independent oracle matched all eleven compiled case outcomes. Both low-CFL
  wave and periodic shock fixtures accepted for FE and SSPRK3. The fixed-final-time
  and adaptive-final-time wave cases accepted. Near vacuum rejected at prefix 1 with
  `invalid-parameters` for both methods. Zero steps rejected at prefix 0 with
  `resource-limit`. The production-CFL case manifests matched the rejected prefixes
  in the measurement table.
- The independent replay checked all four scope exclusions, paired flags, trace capture
  across snapshots, missing and wrong provenance, and nonfinite and tampered energy
  words. The E1, E1S and E1I-M payloads matched the pinned driver after provenance
  substitution. Lean proves the E1E-3 scope predicate. The driver behavior is
  witnessed by these controls.
- The hosted artifact preserves all 805 inherited raw theorem types and adds the 14
  result bindings. All 14 use only `propext`, `Classical.choice` and `Quot.sound`
  or a subset. The raw-types SHA-256 is
  `12dde54743f3e4f11309eec238599a8ba9b27b491459763ad5b2eb62f829a122`.

The certificate bounds arithmetic discrepancy relative to the exact-real discrete
Euler trajectory at decoded inputs. It assumes faithful compiled execution,
agreement of native Float with Float.Model, faithful word recovery and accurate
build provenance. Independent implementation acceptance is pending.
