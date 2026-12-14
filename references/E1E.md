# E1E interval certificate for first-order uniform Euler

[Independent scope freeze](../reviews/E1E/Contract_Freeze.md) ·
[Result bindings](../specifications/E1E-results.json) ·
[Independent implementation acceptance](../reviews/E1E/Acceptance.md)

- E1E-1 verifies dyadic square-root endpoints by rational squaring. Every input to a
  successful Forward Euler stage satisfies the density and pressure floors throughout
  its enclosure. The public `eulerStage` runs `mapM (auditEulerState gamma)` over the
  interval input cells, then evaluates and materializes the pinned first-order uniform
  Forward Euler dispatch. The interval evaluation uses the existing guarded division and
  encloses the real Rusanov speed. [Euler interval evaluation](../CFDLean/Exec/E1/EulerInterval.lean)
- E1E-2 reuses the first-order uniform Euler dispatch for FE and SSPRK3. The generic
  checker binds the recorded native words at every executed step and advances the
  previous enclosure. Each component's distance to the exact-real discrete successor
  is bounded by the maximum distance to its interval endpoints.
  [Euler checker](../CFDLean/Exec/E1/EulerIntervalTrajectory.lean) ·
  [Generic trajectory theorem](../CFDLean/Exec/E1/IntervalTrajectory.lean) ·
  [Uniform FE refinement](../CFDLean/Exec/FV1DRefinement.lean) ·
  [SSPRK3 refinement](../CFDLean/Exec/FV1DUnifiedSSPRefinement.lean)
- E1E-3 adds opt-in case-only evidence. The Lean binding characterizes the resolved
  scope predicate. Independent replay witnesses flag pairing, trace capture, provenance
  and legacy serialization in the trusted driver.
  [Run evidence](../docs/guides/run-output.md#e1e-evidence-for-uniform-first-order-euler) ·
  [Driver replay](../benchmarks/ReviewCases/e1e_driver_replay.py)
- E1E-4 runs exact rational controls, an independent native binary64 replay,
  admissibility and word-binding rejection controls, and a measurement matrix.
  Timings, widths and achieved horizons are empirical.
  [Archived compiled replay](https://github.com/rois1995/CFD_Lean/blob/34ee30775baa0a41d73f01f24f5ed03010ded06d/benchmarks/E1EulerIntervalReplay.lean) ·
  [Independent oracle](../benchmarks/ReviewCases/e1e_euler_oracle.py)

E1E bounds arithmetic discrepancy relative to the exact-real discrete trajectory of the
decoded inputs. The result assumes faithful compiled kernel and checker execution,
agreement of native Float with Float.Model, faithful word recovery and accurate build
provenance.
