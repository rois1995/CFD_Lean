# Independent MD-MUSCL-X kernel implementation acceptance

The independent reviewer accepted the implementation of MD-MUSCL-X-I/E/S in
[PR #118](https://github.com/rois1995/CFD_Lean/pull/118), conditional on updating the branch
to develop, regenerating evidence in CI, and verifying the final head.

| Review input | Revision |
| --- | --- |
| Reviewed implementation | `a000f4e627c6e218f828bfc07aac4afb2e12fae1` |
| Develop baseline after PR #119 | `51aed67e4f72d224355742e2222d7f5d533cba18` |
| Implementation after develop sync | `1f5173453c0b327277aeaad3e84d99a7cf369025` |
| Frozen proposal | `8585f8006b93be9bacb14a7dce0fbd50daf78127` |

Hosted Integration and Documentation CI passed on the reviewed head.
[Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/46839801495) ·
[Documentation CI](https://github.com/rois1995/CFD_Lean/actions/runs/46839801236)

The kernel, exact-real refinement and rational replay sources are byte-identical across the
two implementation revisions. Acceptance covers indexed stencil and factor correspondence,
per-face transfers and Forward Euler refinement, and SSPRK2/3 refinement with constant and
amount preservation. The periodic driver, native regression and empirical convergence study
require a separate implementation review. This verdict covers exact-real refinement.

The [reviewed result bindings](../../specifications/MD-muscl-exec-results.json) are:

- MD-MUSCL-X-I · `CFDLean.Exec.Mesh2D.PeriodicMUSCL.incidences_refine`, `CFDLean.Exec.Mesh2D.PeriodicMUSCL.rawGradients_refine`, `CFDLean.Exec.Mesh2D.PeriodicMUSCL.factors_refine`
- MD-MUSCL-X-E · `CFDLean.Exec.Mesh2D.PeriodicMUSCL.refStep_first`, `CFDLean.Exec.Mesh2D.PeriodicMUSCL.refStep_musclNone`, `CFDLean.Exec.Mesh2D.PeriodicMUSCL.refStep_musclBJ`, `CFDLean.Exec.Mesh2D.PeriodicMUSCL.traces_refine`, `CFDLean.Exec.Mesh2D.PeriodicMUSCL.transfers_refine`, `CFDLean.Exec.Mesh2D.PeriodicMUSCL.residual_refine`, `CFDLean.Exec.Mesh2D.PeriodicMUSCL.forwardEuler_refine`
- MD-MUSCL-X-S · `CFDLean.Exec.Mesh2D.PeriodicMUSCL.ssprk2_refine`, `CFDLean.Exec.Mesh2D.PeriodicMUSCL.ssprk3_refine`, `CFDLean.Exec.Mesh2D.PeriodicMUSCL.ssprk2_invariants`, `CFDLean.Exec.Mesh2D.PeriodicMUSCL.ssprk3_invariants`
