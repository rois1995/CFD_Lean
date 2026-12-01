# Independent MD-MUSCL implementation acceptance

The independent reviewer accepted MD-MUSCL-F/B/Z/K/C/R/A in
[PR #115](https://github.com/rois1995/CFD_Lean/pull/115) with no blocking items.

| Review input | Revision |
| --- | --- |
| Reviewed implementation | `b9c00f6f5b726230887827f6d1831b656789b9b2` |
| Reviewed base | `e6e3b20d9bde21fdcb004dfc1a56b45c05ddbd33` |
| Frozen proposal | `309058d8a910e8b0bfa6d3f689256039fed40490` |

Hosted Integration and Documentation CI passed on the reviewed head.
[Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/46620147321) ·
[Documentation CI](https://github.com/rois1995/CFD_Lean/actions/runs/46620147231)

Acceptance covers the cellwise factor, trace bounds, the first-order reduction, constant preservation,
conservation, relabeling, and affine recovery on nonwrapping cardinal stencils with local `AffineSamples`.
The oracle and Lean replays cover both periodic seams and both mesh variants. The reviewed Lean sources
and the 24 theorem types are preserved. Reversal remains covered by the supporting lemmas and exact replay.
Executable refinement and SSP composition require the separate MD-MUSCL-X freeze.

The [reviewed result bindings](../../specifications/MD-muscl-results.json) are:

- MD-MUSCL-F · `CFDLean.ScalarMUSCL.factorAt_range`, `CFDLean.PeriodicScalarMUSCL.factor_eq_factorAt`
- MD-MUSCL-B · `CFDLean.ScalarMUSCL.factorAt_bound`, `CFDLean.PeriodicScalarMUSCL.trace_bounds`
- MD-MUSCL-Z · `CFDLean.ScalarMUSCL.tracesWithFactor_zero`, `CFDLean.ScalarMUSCL.fluxWithFactor_zero`, `CFDLean.ScalarMUSCL.residualWithFactor_zero`, `CFDLean.ScalarMUSCL.stepWithFactor_zero`
- MD-MUSCL-K · `CFDLean.PeriodicScalarMUSCL.rawGradient_constant`, `CFDLean.PeriodicScalarMUSCL.factor_constant`, `CFDLean.PeriodicScalarMUSCL.traces_constant`, `CFDLean.PeriodicScalarMUSCL.residual_constant`, `CFDLean.PeriodicScalarMUSCL.step_constant`
- MD-MUSCL-C · `CFDLean.PeriodicScalarMUSCL.residual_balance`, `CFDLean.PeriodicScalarMUSCL.step_balance`
- MD-MUSCL-R · `CFDLean.ScalarMUSCL.factorAt_reindex`, `CFDLean.ScalarMUSCL.limited_reindex`
- MD-MUSCL-A · `CFDLean.ScalarMUSCL.factorAt_of_hull`, `CFDLean.PeriodicScalarMUSCL.half_incidenceOffset`, `CFDLean.PeriodicScalarMUSCL.offsets_in_hull`, `CFDLean.PeriodicScalarMUSCL.chart_neighborDisplacement`, `CFDLean.PeriodicScalarMUSCL.rawGradient_affine`, `CFDLean.PeriodicScalarMUSCL.factor_affine`, `CFDLean.PeriodicScalarMUSCL.traces_affine`
