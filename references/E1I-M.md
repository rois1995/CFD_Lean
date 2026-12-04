# E1I-M interval certificate for uniform Burgers MUSCL

[Independent scope freeze](../reviews/E1I-M/Contract_Freeze.md) ·
[Result bindings](../specifications/E1I-M-results.json)

- E1I-M-1 audits the determinant product at every owner cell before executing each guarded
  FE stage. The audit agrees with the real sign for every enclosed pair of differences.
  The interval evaluation invokes the original limiter Euler step and SSP blends.
  [Guard and stage refinements](../CFDLean/Exec/E1/IntervalLimiter.lean) ·
  [Exact-real discrete scheme](../CFDLean/Exec/LimiterRefinement.lean)
- E1I-M-2 instantiates the accepted generic trajectory checker for FE, SSPRK2 and SSPRK3.
  Each native output is bound to the accepted uniform MUSCL dispatch. The enclosure advances
  from the previous enclosure, and the endpoints bound the arithmetic discrepancy per cell
  at every prefix. [MUSCL specialization](../CFDLean/Exec/E1/IntervalLimiter.lean) ·
  [Generic checker](../CFDLean/Exec/E1/IntervalTrajectory.lean)
- E1I-M-3 adds opt-in case-only evidence with precision, scope, provenance, both budgets,
  every observed word and the acceptance or rejection. The Lean binding characterizes the
  scope predicate. Independent replay controls witness flag pairing, payload fields, full
  step capture, provenance, and legacy byte-identity in the trusted driver.
  [Run evidence](../docs/guides/run-output.md) · [Driver controls](../benchmarks/ReviewCases/e1im_driver_replay.py)
- E1I-M-4 exercises all six limiters and three integrators with compiled and independent
  rational and native replays. Hosted case controls exercise the scope predicate, sign rejection,
  provenance, word binding, and legacy flag coexistence.
  [Compiled replay](../benchmarks/E1IntervalLimiterReplay.lean) ·
  [Independent oracle](../benchmarks/ReviewCases/e1im_muscl_oracle.py) ·
  [Case evidence replay](../benchmarks/ReviewCases/e1im_driver_replay.py)

Acceptance bounds arithmetic discrepancy relative to the exact-real discrete trajectory of the
decoded inputs. The result assumes faithful compiled kernel and checker execution, agreement of
native Float with Float.Model, faithful word recovery and accurate build provenance.
The [independent implementation review](../reviews/E1I-M/Acceptance.md) accepted E1I-M-1 through E1I-M-4.
