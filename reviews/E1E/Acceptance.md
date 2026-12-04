# Independent E1E implementation acceptance

The independent reviewer accepted E1E-2 through E1E-4 in
[PR #140](https://github.com/rois1995/CFD_Lean/pull/140) at
`65a67bed860a1a564561aae0314bfbe279c55149` on develop `49145dc33c8c0eb490ab1dc7830247561d16566e`.
The frozen amendment is `aff45e8749c0068c22e80e5b5c8e348fff3dad29`.
The kernel and driver revision is `1cc3a42f38a24d7f77d655106a185441ac805ace`.
The reviewer also approved E1E-1 conditional on making `eulerStage` public.
That visibility change discharges the condition and exposes the premise of
`eulerStage_admissible` to downstream modules.
[Scope freeze](Contract_Freeze.md) · [Proof map](../../references/E1E.md) ·
[Result map](../../specifications/E1E-results.json)

## Accepted bindings

- **E1E-1**. `checkedSqrt_encloses`, `sqrtInterval_encloses`, `evalSqrt_fits`,
  `auditEulerState_sound`, `eulerStage_admissible`, `eulerSpeed_fits`.
- **E1E-2**. `firstOrderEuler_valid_irrelevant`, `auditedEulerStep_eq`,
  `auditedEulerStep_fits`, `unpackEuler_packEuler`, `packEuler_unpackEuler`,
  `eulerAdapter_sound`, `checkEuler_sound`.
- **E1E-3**. `eulerScopeReason_none_iff`.
- **E1E-4**. Compiled and independent replay controls.

The checker bounds arithmetic discrepancy per conserved component and per accepted
prefix against the exact-real discrete trajectory at the decoded inputs. The result
assumes faithful compiled kernel and checker execution, agreement of native Float
with Float.Model, faithful word recovery and accurate build provenance.

E1E-3's Lean binding characterizes the resolved scope predicate. Flag pairing,
payload serialization, capture of every executed step, provenance and legacy
byte-identity are trusted driver operations with independent replay controls.
The hosted replay checked all eleven frozen cases and compared E1, E1S and E1I-M
payloads against the pinned driver after provenance substitution.
[Driver replay](../../benchmarks/ReviewCases/e1e_driver_replay.py)

## Hosted native replay and empirical cost

The [Integration CI run](https://github.com/rois1995/CFD_Lean/actions/runs/47371226641/job/145174326348)
built implementation `869cb4d5ad55cf25f900754e906da26743ae7c54` at CI merge revision
`6f0ccbd2f1712d2406f99724eb44df6fef6b2600`. The develop base is `49145dc33c8c0eb490ab1dc7830247561d16566e`,
which includes the E1E freeze merge `a094b415b85afeee56ddd53770933eace73f58aa`.
The reviewed scope amendment is `aff45e8749c0068c22e80e5b5c8e348fff3dad29`.
The kernel and driver revision is `1cc3a42f38a24d7f77d655106a185441ac805ace`.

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

The reviewed head passed Integration and Documentation CI. The on-demand paranoid
comparator was skipped. The independent reviewer checked the proofs, source pins,
committed evidence and the measured widths, bounds and rejection prefixes.
[Reviewed Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/47375991985) ·
[Reviewed Documentation CI](https://github.com/rois1995/CFD_Lean/actions/runs/47375991713) ·
[Implementation evidence](Implementation_Evidence.md)
