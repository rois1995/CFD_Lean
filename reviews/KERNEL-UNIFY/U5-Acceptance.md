# KERNEL-UNIFY U5 acceptance

The [independent scope review](https://github.com/rois1995/CFD_Lean/pull/200#issuecomment-7507449415)
froze the [U5 proposal](../../specifications/KERNEL-UNIFY-U5-proposal.md)
at `c5229ddfad976fd641f3ae14f3c3f41f9f1baf84` after
[Integration](https://github.com/rois1995/CFD_Lean/actions/runs/47993336020)
and [Documentation](https://github.com/rois1995/CFD_Lean/actions/runs/47993335825)
passed. The record covers the five independently accepted implementation
tranches integrated by `942501fb1eb59196be0544ac16010c556eca8e5a`, the merge
of the [generic-interval acceptance record](https://github.com/rois1995/CFD_Lean/pull/215).
The [result map](../../specifications/KERNEL-UNIFY-U5-results.json) aggregates
their 47 accepted declaration bindings by reference to the tranche result maps.

## Qualified implementations

| Tranche and reviewed head | Claims and original replay evidence |
| --- | --- |
| [E1I-B direct interval](U5-E1I-B-Acceptance.md), `a0baee3` | KU5-A, KU5-L, KU5-D and KU5-P. FE and SSPRK3 match the five exact-prefix observations, rounded endpoints, decoded native words and weighted bounds. All 13 ordered rejections, resource and arithmetic failures, and the late-stage endpoint failure match. The 12 paired checker time ratios against U4 range from 1.016× to 1.045×. [Bound replay](../../evidence/E1/u5-e1i-b-paired-replay.json) |
| [E1I-M audited limiter](U5-E1I-M-Acceptance.md), `4a76b57` | KU5-L, KU5-D and KU5-P. The direct audited path retains the internal SSPRK2 witness, all 18 native controls, ordered rejections and the 25 paired driver cases. The late sign audit rejects at the second FE stage. The SSPRK3 cost ratio is 0.587× against the pinned production checker and 1.030× against the U3 shared checker. The production comparison passes its 1.2× gate. [Bound replay](../../evidence/E1/u5-e1i-m-paired-replay.json) |
| [E1W-B restart](U5-E1W-B-Acceptance.md), `acb6fd1` | KU5-R and KU5-P. The generic recurrence composes a checked defect, norm conversion and stability. The Burgers binding uses the accepted stage-domain and contraction witnesses with fixed dx-weighted L¹, `B = L = 1`. All 4,000 prefixes reproduce the exact observations, along with 22 ordered rejection controls and the radius-sensitive second FE stage. Each qualification case remains below 60 s. [Bound replay](../../evidence/E1/u5-e1w-b-paired-replay.json) |
| [Burgers shadow](U5-Shadow-Acceptance.md), `6627435` | KU5-A and KU5-S. The fixed-grid scalar covers signed floor, exact decoding, containment and checked sign. For both internal and external centers, the four-step FE and SSPRK3 traces match every native stage word and exact defect, radius, native distance and total. The compiled checker rejects the frozen malformed, altered, out-of-domain and over-budget inputs. The budget is `2^-18`; times are observations. [Bound replay](../../evidence/E1/u5-shadow-replay.json) |
| [Generic dyadic interval](U5-Generic-Interval-Acceptance.md), `99e7e33` | KU5-A and KU5-L. Aligned interval and real views exercise lift, interior and tagged exterior transfer, ordered scatter with a self-face, positive mass, FE and every labelled slot. The independent oracle matches both endpoints and exact values. Dedicated controls exercise sign, division, square-root domains, invalid shape and the second-FE measure failure; the compiled E1I-B and E1I-M regression observations match. Negation, absolute value and maximum use the earlier accepted primitive witnesses and reused arithmetic controls. [Bound replay](../../evidence/E1/u5-generic-interval-replay.json) |

Each implementation record gives the exact reviewed head, source and replay
digests, toolchain and runner provenance, applicable CI and comparator
disposition. For the generic interval tranche, the
[evidence regeneration step and upload](https://github.com/rois1995/CFD_Lean/actions/runs/48202278323)
succeeded after the expected stale committed-evidence fixture failure.
The regenerated evidence passed Integration on the reviewed implementation
head. No new trusted comparator challenge was introduced by these tranches.

## Retained checker dispositions

The comparison from the accepted U4 baseline
`7ccb7068e24ec17fdbfc168e89627104cb70d77f` to the U5 acceptance baseline
finds byte-identical retained checker sources and historical E1 replay
files. The verifier checks the accepted U3 bindings and raw types on
Integration. All 913 U4 pretty and raw types are preserved and U5 adds
47 accepted declarations. The sole U5 production driver change is the
E1I-M import and call replacement inside the existing capacity guard.
The pinned source and statement records for each retained route are
linked below.

| Retained checker | Disposition and pins |
| --- | --- |
| E1 one-step | Keep the exact rational `checkStep` and the U3 bridge. [Budget source](../../CFDLean/Exec/E1/Budget.lean) · [U3 acceptance](U3-E1-Acceptance.md) |
| E1P | Keep the exact FE `checkPropagation` and stability-based propagation. [Checker source](../../CFDLean/Exec/E1/PropagationChecker.lean) · [U3 acceptance](U3-E1P-Acceptance.md) |
| E1S | Keep `checkTrace`, its rational budgets and five native observations. [Checker source](../../CFDLean/Exec/E1/SSPRK3Checker.lean) · [U3 acceptance](U3-E1S-Acceptance.md) |
| E1M | Keep the exact rational `checkLimiterStep` and its U3 bridge. [Checker source](../../CFDLean/Exec/E1/LimiterChecker.lean) · [U3 acceptance](U3-E1M-Acceptance.md) |
| E1E | Keep `checkEuler` in the production driver and retain the accepted U3 Euler witnesses and replay. Any replacement must meet the existing same-runner threshold or have an independently accepted exception. [Checker source](../../CFDLean/Exec/E1/EulerIntervalTrajectory.lean) · [U3 acceptance](U3-E1E-Acceptance.md) · [Open U4 cost item](U4-Acceptance.md#open-e1e-ssprk3-cost-item) |

E1T and the E1W-E certificate keep their separate scope and gates. The
retained-reference call-site fence and broader structural edit-scope
checks remain follow-ups. The proposed general same-runner 1.2× target
is separate from the already frozen checker-specific gates. The
v0.2.0 release requires the owner's explicit approval and the release CI.
