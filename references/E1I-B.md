# E1I-B dyadic Burgers trajectory certificate

[Independent scope freeze](../reviews/E1I-B/Contract_Freeze.md) ·
[Result bindings](../specifications/E1I-B-results.json)

- E1I-B-1 uses integer endpoint numerators over a common power of two. Floor and ceiling produce the
  rounded endpoints. The four product and quotient extrema enclose their real operations. The
  division guard excludes zero throughout the divisor. Tri-state comparisons certify each determined
  answer on the interval pair. [Dyadic backend](../CFDLean/Exec/E1/DyadicInterval.lean)
- E1I-B-2 instantiates the original kernels with fallible interval scalars. Each primitive forwards
  operand errors, and a successful array traversal consumes only successful results. The total
  maximum hull covers overlapping Rusanov speed intervals. The existing real array refinements
  identify the exact discrete scheme. [Interval kernel refinement](../CFDLean/Exec/E1/IntervalKernel.lean) ·
  [Real array refinements](../CFDLean/Exec/Refinement.lean)
- E1I-B-3 starts from exact decoded singleton cells. Each native successor is compared word for word
  with the pinned kernel. The interval state started at the same decoded inputs advances independently.
  For every prefix, each exact cell belongs to its computed enclosure and its discrepancy from the
  decoded observation is bounded by the maximum distance to the two endpoints.
  [Trajectory checker and soundness](../CFDLean/Exec/E1/IntervalTrajectory.lean)
- E1I-B-4 compares the compiled certificate with short rational replays, reuses the E1P/E1S checkers,
  and exercises the near-sonic, plateau and rejection controls. The measured interval growth, timings
  and E1P/E1S comparisons are empirical.
  [Compiled replay](../benchmarks/E1IntervalReplay.lean) · [Independent proposal oracle](../benchmarks/ReviewCases/e1i_burgers_oracle.py)

```sh
lake build --wfail e1IntervalReplay
lean --version
git rev-parse HEAD
uname -sm
sha256sum .lake/build/bin/e1IntervalReplay
.lake/build/bin/e1IntervalReplay --measure
```

The claim is an arithmetic discrepancy bound against the exact-real discrete trajectory at the
decoded inputs. Native interpretation assumes faithful compiled kernel and checker execution,
agreement of native Float with Float.Model, faithful word recovery and accurate build provenance.
The [independent implementation review](../reviews/E1I-B/Acceptance.md) accepted E1I-B-1 through E1I-B-4.
