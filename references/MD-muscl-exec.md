# Indexed periodic scalar MUSCL and SSP

The [independent freeze](../reviews/MD-MUSCL-X/Contract_Freeze.md) covers the indexed
first-order, unlimited MUSCL and Barth–Jespersen limited MUSCL modes.
The exact-real kernel and refinement have
[independent implementation acceptance](../reviews/MD-MUSCL-X/Acceptance.md).
The refinements apply to arbitrary real states, velocity and timestep without an
admissibility or CFL hypothesis.

| Claim | Proof route |
| --- | --- |
| MD-MUSCL-X-I | Interpret the indexed labels and offsets using MD-MESH and LR-A1. The raw solve reduces to the LR-A1 Cramer formula. The two comparison branches and the zero case then agree with the accepted cellwise factor. |
| MD-MUSCL-X-E | Use MD-MESH-X `geometry_refines` and MD-MESH-LR `seam_refines` at the same `faceIndex` to align the endpoints, area and incident offsets. Reuse upwind and scatter refinement, then transport the residual by the cell and face equivalences. The volume update agrees entrywise with the mode's exact-real step. |
| MD-MUSCL-X-S | Reading the componentwise blends commutes with the Shu–Osher coefficients. The exact Euler equality applies at each new stage input. The existing SSP fixed-point and linear functional results preserve constants and scalar amount. |

For first order, the zero-factor lemmas identify the real reference traces with the
two cell means, the transfer with `ScalarAdvection.interiorFlux`, and the residual and
update with the SA geometry operations. The unlimited references unfold to the
`ScalarMUSCL` factor-one definitions. The limited references unfold to the corresponding
`PeriodicScalarMUSCL` definitions.

The [Lean rational replay](../benchmarks/ReviewCases/PeriodicMUSCL.lean) exercises the actual indexed
kernel for all three reconstructions and time integrators. It compares with the
[independent oracle](../benchmarks/ReviewCases/md_muscl_exec_oracle.py), including the changed limited
factors at the first Euler stage and the SSPRK3 blend. The exact outputs and invariants use rational
arithmetic. The [result map](../specifications/MD-muscl-exec-results.json) binds the ℝ refinements.

MD-MUSCL-X is complete. The [periodic `fv2d` driver and native regression](../docs/guides/run-output.md#periodic-scalar-advection-in-fv2d)
have [independent implementation acceptance](../reviews/MD-MUSCL-X/Driver_Acceptance.md)
under the same freeze. The [resolution study](../reviews/MD-MUSCL-X/Driver_Study.md)
records empirical binary64 errors against closed-form transported cell averages.
