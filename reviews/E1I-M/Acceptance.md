# Independent E1I-M implementation acceptance

The independent implementation reviewer accepted E1I-M-1 through E1I-M-4 in
[PR #138](https://github.com/rois1995/CFD_Lean/pull/138) at
`040d7e568955800d29c7a53ce83442591e089346`, based on develop `2f3a28d8d47d293aaad36a34a517165738b84d59`. The independent contract was frozen at
`7b178be0a229b460597a247526608ed09c5519dd`. The kernel and interval baseline is
`4f45bbad0af866ce6d20ab509aa3ad08188985c8` and the case-only driver baseline is
`f380a64a615e035c7b071a01c9c461ffe8253057`.

## Accepted bindings

- **E1I-M-1**. `auditSign_agrees`, `audit_guard_agrees`, `limiterSlope_fits`, `auditedStep_eq`, `auditedStep_fits`
- **E1I-M-2**. `musclAdapter_sound`, `checkMuscl_sound`
- **E1I-M-3**. `musclScopeReason_none_iff`
- **E1I-M-4**. Compiled and independent replay controls.

E1I-M-1 proves coverage and agreement of the owner-cell sign audits and inclusion for the six
limiter kernels and three integrators. E1I-M-2 binds the observed words and encloses the
exact-real discrete trajectory at every accepted prefix for decoded inputs. The accepted
real kernel refinements identify the underlying E0c schemes. The arithmetic result assumes
faithful compiled kernel and checker execution, agreement of native Float with Float.Model,
faithful word recovery and accurate build provenance.

E1I-M-3's Lean binding characterizes the resolved scope predicate. Flag pairing, payload
serialization, capture of every executed step, provenance, and legacy byte-identity are
trusted driver operations with independent replay controls. The hosted controls ran all 25
frozen case fixtures and replayed every accepted manifest from its own words. The E1 and E1S
legacy comparison substituted only the executable hash and claimed build revision.
[Driver replay](../../benchmarks/ReviewCases/e1im_driver_replay.py)

The artifact adds eight theorem types and preserves all 797 inherited types. The raw-type
SHA-256 is `c0a7da8d53e273866fe00fe1053cff8610c1c41f92c3bb61a10237334a19d9b9`.
The audit reports only `propext`, `Quot.sound` and, where required, `Classical.choice`.
The accepted interval sources differ by the approved `undecidedSign` constructor line.
[Scope freeze](Contract_Freeze.md) · [Proof map](../../references/E1I-M.md) · [Result map](../../specifications/E1I-M-results.json)

## Hosted native replay and empirical cost

The [Integration checks / Lean verification job](https://github.com/rois1995/CFD_Lean/actions/runs/47329766102/job/145030118462)
ran `.lake/build/bin/e1IntervalLimiterReplay --measure` in the
**Check proposed arithmetic and finite-volume controls** step. The workflow at that revision
included the opt-in invocation. The same command reproduces the measurement after building
`e1IntervalLimiterReplay` at that checkout.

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

The independent periodic tile reproduced all three reported extrema. The measured widths,
bound, timing and accepted horizon apply to this fixture.
[Implementation evidence and replay command](Implementation_Evidence.md)

Integration and Documentation CI passed on the reviewed implementation head. The
on-demand paranoid comparator was skipped. The independent reviewer checked the proofs,
pins and committed evidence and accepted the implementation.
[Reviewed Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/47335239852) ·
[Reviewed Documentation CI](https://github.com/rois1995/CFD_Lean/actions/runs/47335239778)
