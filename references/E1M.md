# E1M uniform Burgers limiter certificate

The [independent scope freeze](../reviews/E1M/Contract_Freeze.md) covers a single Forward Euler step
of the uniform periodic E0c kernel. The [result map](../specifications/E1M-results.json) binds the
implementation results. The [independent review](../reviews/E1M/Acceptance.md) accepted E1M-1 through E1M-3.

To instantiate the rational limiter step downstream, use
`open scoped CFDLean.Exec.E1 CFDLean.Exec.E1.E1M` for the rational `Scalar` and `ScalarSign` instances.

| Result | Proof or control |
| --- | --- |
| E1M-1 | [Limiter](../CFDLean/Exec/E1/Limiter.lean) proves agreement of the strict sign test and commutation of the exact rational step with the real cast. Apply the accepted `limiterEulerStepArray_refines` to identify the real array step with E0c. |
| E1M-2 | [LimiterChecker](../CFDLean/Exec/E1/LimiterChecker.lean) uses independent rounding budgets and binds supplied observations word for word. The rational reference takes its own exact branches. The per-cell theorem applies even when the Float branch differs. |
| E1M-3 | [Native replay](../benchmarks/E1LimiterReplay.lean) checks the exact cells and binary64 words pinned by the [independent oracle](../benchmarks/ReviewCases/e1m_limiter_oracle.py), checker decisions, branch flips and 4,096-cell smoke controls. |

```sh
python3 benchmarks/ReviewCases/e1m_limiter_oracle.py
lake build --wfail e1LimiterReplay
sha256sum .lake/build/bin/e1LimiterReplay
.lake/build/bin/e1LimiterReplay
```

The check compares each final cell to a single exact-real E0c step on the represented parameters and
inputs. The caller supplies the nonnegative rational absolute budget. Native interpretation assumes
faithful compiled kernel and checker execution, agreement of native Float with Float.Model including
word recovery, and faithful build provenance. E1I propagation and driver integration have separate
scope. Initialization, timestep selection and discretization error are outside the bound.
