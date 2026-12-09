# Periodic 2D Burgers implementation

[Contract](../specifications/MD-burgers-2d-proposal.md) ·
[Independent freeze](../reviews/MD-BURGERS-2D/Contract_Freeze.md) ·
[Result bindings](../specifications/MD-burgers-2d-results.json)

The [indexed kernel](../CFDLean/Exec/PeriodicBurgers.lean) reads the accepted LR-A1 and Barth–Jespersen
traces, computes one area-integrated Burgers Rusanov transfer per face, and feeds the accepted scatter and
advance. Its SSP adapters agree definitionally with the accepted advection composition. The
[real refinement module](../CFDLean/Exec/PeriodicBurgersRefinement.lean) binds all six claims.

| Claim | Main declarations and proof |
| --- | --- |
| C | `residual_balance`, `step_balance`, `ssp_balance` apply fixed-mesh balance and the SSP linear-functional lemmas. |
| K | `traces_constant`, `residual_constant`, `step_constant`, `ssp_constant` use the zero gradient, equal-state transfer, and mesh closure. |
| R | `traces_reindex` transports LR-A1 gradients and limiter factors. `transfers_reindex`, `residual_reindex`, `step_reindex`, `ssp_reindex` transport the transfer, conservative update, and affine stage blends. |
| Z | `tracesWith_zero`, `transfersWith_zero`, `residualWith_zero`, `forwardEulerWith_zero`, `sspWith_zero` specialize the supplied factors to zero at every stage. |
| E | `traces_refine`, `flux_refines`, `transfers_refine`, `residual_refine`, `forwardEuler_refine` use the accepted trace, geometry and scatter correspondences. |
| S | `ssprk2_refine` and `ssprk3_refine` transport the indexed Forward Euler call and each blend to `Time.SSP`. |

The [rational replay](../benchmarks/ReviewCases/PeriodicBurgers.lean) exercises the production definitions.
The [native adapter](../FV2Burgers.lean) checks traces, dissipation and rates and uses the existing stage
clock. The proof layer is exact real. Native regressions and finite-resolution studies measure compiled
behavior. [Independent implementation acceptance](../reviews/MD-BURGERS-2D/Implementation_Acceptance.md).
