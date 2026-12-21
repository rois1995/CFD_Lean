<!-- Generated file. Edit its sources and rerun `python3 scripts/generate_capabilities.py`. -->
# CFD_Lean capabilities

The registry records the status of each capability at the checked-out revision. Acceptance applies to the linked results and their stated hypotheses. Exact-real refinement and native arithmetic have separate evidence.

✅ Accepted · 🟡 Implemented / awaiting acceptance · 🧪 Proposal or scientific review · ⬜ Planned

[GRAPHML](generated/graphs/capabilities.graphml) · [DOT](generated/graphs/capabilities.dot) · [JSON](generated/graphs/capabilities.json)
 · [Full Mermaid source](generated/capabilities.mmd)

```mermaid
flowchart TD
    n_0["CFD_Lean"]
    n_1["Physics"]
    n_2["Finite volume"]
    n_3["Composable finite-volume blocks"]
    n_4["Periodic finite volume in 1D"]
    n_5["Reconstruction"]
    n_6["Time integration"]
    n_7["Execution"]
    n_8["Verification"]
    n_9["Machine arithmetic"]
    n_10["Multidimensional"]
    n_11["Future refinement and backends"]
    n_0 --> n_1
    n_0 --> n_2
    n_2 --> n_3
    n_2 --> n_4
    n_2 --> n_5
    n_0 --> n_6
    n_0 --> n_7
    n_0 --> n_8
    n_0 --> n_9
    n_0 --> n_10
    n_0 --> n_11
```

## Capability evidence

| Capability | Status | Evidence and documentation |
| --- | --- | --- |
| Scalar Burgers flux and Rusanov consistency | ✅ Accepted | [B0-F](../specifications/Burgers-B0-results.json), [Burgers-B0.md](../references/Burgers-B0.md) |
| Ideal-gas Euler state, admissibility and physical flux | ✅ Accepted | [M1](../specifications/M1.md), [M1.md](../references/M1.md) |
| First-order invariant-domain block contracts | ✅ Accepted | [BLK-LOCAL](../specifications/CONTRACTS-BLK-results.json), [BLK-FE](../specifications/CONTRACTS-BLK-results.json), [BLK-TIME](../specifications/CONTRACTS-BLK-results.json), [BLK-INST](../specifications/CONTRACTS-BLK-results.json), [BLK-PATH](../specifications/CONTRACTS-BLK-results.json), [BLK-EXT](../specifications/CONTRACTS-BLK-results.json), [BLK-Acceptance.md](../reviews/CONTRACTS/BLK-Acceptance.md), [block-extensions.md](guides/block-extensions.md) |
| Shared Burgers HLL transfer and guarded steps | ✅ Accepted | [BLK-HLLX](../specifications/CONTRACTS-BLK-HLLX-results.json), [BLK-HLLX-Acceptance.md](../reviews/CONTRACTS/BLK-HLLX-Acceptance.md), [upgrade-v0.3.md](guides/upgrade-v0.3.md) |
| Reconstructed invariant-domain steps and stage prefixes | ✅ Accepted | [BLK-HO](../specifications/CONTRACTS-BLK-HO-results.json), [BLK-HO-Acceptance.md](../reviews/CONTRACTS/BLK-HO-Acceptance.md), [upgrade-v0.3.md](guides/upgrade-v0.3.md) |
| Uniform Burgers and Euler Rusanov step | ✅ Accepted | [FV1D](../specifications/FV1D-results.json), [Acceptance.md](../reviews/FV1D/Acceptance.md) |
| Nonuniform geometry and exact-real updates | ✅ Accepted | [FVN](../specifications/FV1D-nonuniform-results.json), [Acceptance.md](../reviews/FVN/Acceptance.md), [FV1D-nonuniform.md](../references/FV1D-nonuniform.md), [Closure_Evidence.md](../reviews/FVN/Closure_Evidence.md) |
| First-order Euler positivity under CFL hypotheses | ✅ Accepted | [FVP](../specifications/FV1D-positivity-results.json), [Acceptance.md](../reviews/FVP/Acceptance.md) |
| Piecewise-constant traces (first order) | ✅ Accepted | [FV1D](../specifications/FV1D-results.json) |
| Uniform Burgers MUSCL and limiter certificates | ✅ Accepted | [B3](../specifications/Burgers-B3-results.json), [B3b](../specifications/Burgers-B3b-results.json), [E0c](../specifications/Burgers-E0c-results.json), [Burgers-B3b.md](../references/Burgers-B3b.md) |
| Shared oriented-trace interface | ✅ Accepted | [U-C](../specifications/FV1D-WENO-reconstruction-results.json), [U-M](../specifications/FV1D-WENO-reconstruction-results.json), [FV1D-WENO-reconstruction.md](../references/FV1D-WENO-reconstruction.md), [Reconstruction_WENO_Final_Review.md](../reviews/FV1D/2026-11-29/Reconstruction_WENO_Final_Review.md), [Acceptance.md](../reviews/FV1D/2026-11-29/Acceptance.md) |
| Burgers WENO and graded reconstruction | ✅ Accepted | [U-W](../specifications/FV1D-WENO-reconstruction-results.json), [G-P](../specifications/FV1D-WENO-reconstruction-results.json), [G-I](../specifications/FV1D-WENO-reconstruction-results.json), [B-F](../specifications/FV1D-WENO-reconstruction-results.json), [B-3](../specifications/FV1D-WENO-reconstruction-results.json), [FV1D-WENO-reconstruction.md](../references/FV1D-WENO-reconstruction.md), [Reconstruction_WENO_Final_Review.md](../reviews/FV1D/2026-11-29/Reconstruction_WENO_Final_Review.md), [Acceptance.md](../reviews/FV1D/2026-11-29/Acceptance.md) |
| Reconstructed Euler traces and executable steps | ✅ Accepted | [FVT](../specifications/FV1D-euler-traces-results.json), [E-T](../specifications/FV1D-WENO-reconstruction-results.json), [E-F](../specifications/FV1D-WENO-reconstruction-results.json), [E-A](../specifications/FV1D-WENO-reconstruction-results.json), [FV1D-euler-traces.md](../references/FV1D-euler-traces.md), [Euler_Reconstruction_Final_Review.md](../reviews/FV1D/2026-11-29/Euler_Reconstruction_Final_Review.md), [Acceptance.md](../reviews/FV1D/2026-11-29/Acceptance.md) |
| Forward Euler (periodic exact-real step) | ✅ Accepted | [FV1D](../specifications/FV1D-results.json), [B1](../specifications/Burgers-B1-results.json) |
| SSPRK2 (scalar exact-real composition) | ✅ Accepted | [B2](../specifications/Burgers-B2-results.json) |
| SSPRK3 (scalar exact-real composition) | ✅ Accepted | [B2](../specifications/Burgers-B2-results.json) |
| Burgers array kernels and exact-real refinement | ✅ Accepted | [E0](../specifications/Burgers-E0-results.json), [E0b](../specifications/Burgers-E0b-results.json), [E0c](../specifications/Burgers-E0c-results.json) |
| Uniform and nonuniform FV1D array refinement | ✅ Accepted | [FVA](../specifications/CONTRACTS-C3-uniform-array-archive-bindings.json), [FVNA](../specifications/FV1D-nonuniform-array-results.json), [Acceptance.md](../reviews/FVNA/Acceptance.md) |
| Native Float / binary64 execution | 🟡 Implemented / awaiting acceptance | [README.md](../CFDLean/Exec/README.md), [FVMain.lean](../FVMain.lean) |
| Trusted statements and proof bridges | ✅ Accepted | [B0](../specifications/Burgers-B0-results.json), [B1](../specifications/Burgers-B1-results.json), [B2](../specifications/Burgers-B2-results.json), [B3](../specifications/Burgers-B3-results.json), [B3b](../specifications/Burgers-B3b-results.json), [B4](../specifications/Burgers-B4-results.json), [E0](../specifications/Burgers-E0-results.json), [E0b](../specifications/Burgers-E0b-results.json), [E0c](../specifications/Burgers-E0c-results.json), [BurgersB0Challenge.lean](../CFDLean/Verification/BurgersB0Challenge.lean), [BurgersB0Verify.lean](../CFDLean/Verification/BurgersB0Verify.lean), [Trusted_Statements_Handoff.md](../reviews/Burgers-Implementation/Trusted_Statements_Handoff.md), [Scientific_Review_2026-11-29.md](../reviews/Burgers-Implementation/Scientific_Review_2026-11-29.md), [Human_Signoff_2026-11-30.md](../reviews/Burgers-Implementation/Human_Signoff_2026-11-30.md) |
| Comparator, catalog and evidence | 🟡 Implemented / awaiting acceptance | [BurgersB0.comparator.json](../Challenges/BurgersB0.comparator.json), [verify.py](../scripts/verify.py), [README.md](../catalog/README.md) |
| E1 one-step binary64 certificate and native replay | ✅ Accepted | [E1](../specifications/E1-results.json), [E1.md](../references/E1.md), [Acceptance.md](../reviews/E1/Acceptance.md) |
| E1M one-step binary64 certificate for uniform Burgers MUSCL | ✅ Accepted | [E1M](../specifications/E1M-results.json), [E1M.md](../references/E1M.md), [Acceptance.md](../reviews/E1M/Acceptance.md) |
| E1I-B dyadic trajectory certificate for first-order Burgers | ✅ Accepted | [E1I-B](../specifications/E1I-B-results.json), [E1I-B.md](../references/E1I-B.md), [Acceptance.md](../reviews/E1I-B/Acceptance.md) |
| E1I-M dyadic trajectory certificate for Burgers MUSCL | ✅ Accepted | [E1I-M](../specifications/E1I-M-results.json), [E1I-M.md](../references/E1I-M.md), [Contract_Freeze.md](../reviews/E1I-M/Contract_Freeze.md), [Acceptance.md](../reviews/E1I-M/Acceptance.md) |
| E1E dyadic trajectory certificate for first-order Euler | ✅ Accepted | [E1E](../specifications/E1E-results.json), [E1E.md](../references/E1E.md), [Contract_Freeze.md](../reviews/E1E/Contract_Freeze.md), [Acceptance.md](../reviews/E1E/Acceptance.md) |
| Median-dual Euler/Roe residual and boundaries | ✅ Accepted | [M2](../specifications/M2-results.json), [M3](../specifications/M3-results.json), [M4](../specifications/M4-results.json), [Euler-Milestones.md](../references/Euler-Milestones.md) |
| Median-dual Euler explicit update | ✅ Accepted | [M5](../specifications/M5-results.json), [Acceptance.md](../reviews/M5/Acceptance.md), [M5.md](../references/M5.md), [Track_B_Review.md](../reviews/M5/Track_B_Review.md) |
| Oriented-face two-triangle control | ✅ Accepted | [two_triangle_fixture](../reviews/FV2D/Two_Triangle_Freeze.md), [OrientedTriangles.lean](../benchmarks/ReviewCases/OrientedTriangles.lean) |
| Fixed-mesh conservative assembly and update | ✅ Accepted | [MD](../specifications/MD-fixed-mesh-assembly-results.json), [MD-fixed-mesh-assembly.md](../references/MD-fixed-mesh-assembly.md), [Acceptance.md](../reviews/MD/Acceptance.md) |
| Fixed-mesh scalar upwind advection | ✅ Accepted | [SA](../specifications/MD-scalar-advection-results.json), [MD-scalar-advection.md](../references/MD-scalar-advection.md), [Acceptance.md](../reviews/SA/Acceptance.md) |
| Fixed geometry and cellwise relabeling | ✅ Accepted | [FG](../specifications/MD-fixed-geometry-results.json), [MD-fixed-geometry.md](../references/MD-fixed-geometry.md) |
| Fixed-mesh 2D scalar linear traces | ✅ Accepted | [LR](../specifications/MD-linear-reconstruction-results.json), [MD-linear-reconstruction.md](../references/MD-linear-reconstruction.md), [Contract_Freeze.md](../reviews/LR/Contract_Freeze.md), [Acceptance.md](../reviews/LR/Acceptance.md) |
| Periodic Cartesian and sheared 2D mesh | ✅ Accepted | [MD-MESH-G](../specifications/MD-periodic-mesh-results.json), [MD-MESH-I](../specifications/MD-periodic-mesh-results.json), [MD-MESH-X](../specifications/MD-periodic-mesh-results.json), [MD-periodic-mesh.md](../references/MD-periodic-mesh.md), [Contract_Freeze.md](../reviews/MD-MESH/Contract_Freeze.md), [Acceptance.md](../reviews/MD-MESH/Acceptance.md) |
| Periodic scalar linear traces and stencil refinement | ✅ Accepted | [LR-A1](../specifications/MD-linear-reconstruction-amendment-1-results.json), [MD-MESH-LR](../specifications/MD-periodic-mesh-results.json), [MD-linear-reconstruction-amendment-1.md](../references/MD-linear-reconstruction-amendment-1.md), [Amendment-1_Contract_Freeze.md](../reviews/LR/Amendment-1_Contract_Freeze.md), [Amendment-1_Acceptance.md](../reviews/LR/Amendment-1_Acceptance.md) |
| Periodic scalar MUSCL and local trace bounds | ✅ Accepted | [MD-MUSCL](../specifications/MD-muscl-results.json), [MD-muscl.md](../references/MD-muscl.md), [Contract_Freeze.md](../reviews/MD-MUSCL/Contract_Freeze.md), [Acceptance.md](../reviews/MD-MUSCL/Acceptance.md) |
| Indexed periodic scalar MUSCL and SSP refinement | ✅ Accepted | [MD-MUSCL-X](../specifications/MD-muscl-exec-results.json), [MD-muscl-exec.md](../references/MD-muscl-exec.md), [Contract_Freeze.md](../reviews/MD-MUSCL-X/Contract_Freeze.md), [Acceptance.md](../reviews/MD-MUSCL-X/Acceptance.md) |
| Periodic 2D Burgers and exact-real SSP refinement | ✅ Accepted | [MD-BURGERS-2D](../specifications/MD-burgers-2d-results.json), [MD-burgers-2d.md](../references/MD-burgers-2d.md), [Contract_Freeze.md](../reviews/MD-BURGERS-2D/Contract_Freeze.md), [Implementation_Acceptance.md](../reviews/MD-BURGERS-2D/Implementation_Acceptance.md) |
| Shared fixed-mesh execution and refinement | ✅ Accepted | [FGA](../specifications/MD-scalar-array-results.json), [E2](../specifications/MD-euler-fv2d-results.json), [MD-euler-fv2d.md](../references/MD-euler-fv2d.md) |
| Indexed scalar face traversal and exact-real refinement | ✅ Accepted | [FGA](../specifications/MD-scalar-array-results.json), [MD-scalar-array.md](../references/MD-scalar-array.md) |
| First-order fixed-mesh Euler and fv2d | ✅ Accepted | [E2](../specifications/MD-euler-fv2d-results.json), [MD-euler-fv2d.md](../references/MD-euler-fv2d.md) |
| Physical Euler boundaries and patch replay in both drivers | 🟡 Implemented / awaiting acceptance | [F8](../specifications/CONTRACTS-FV-EULER-BOUNDARY-bindings.json), [f8-euler-boundaries.md](guides/f8-euler-boundaries.md) |
| Checked first-order polygonal Euler stages and replay | 🟡 Implemented / awaiting acceptance | [F9](../specifications/CONTRACTS-FV-EULER-HO-results.json), [f9-euler-stages.md](guides/f9-euler-stages.md), [CONTRACTS-FV-EULER-HO-indexed-first-order.md](../specifications/CONTRACTS-FV-EULER-HO-indexed-first-order.md) |
| ALE | ⬜ Planned | [FUTURE.md](../roadmap/FUTURE.md) |
| AMR | ⬜ Planned | [FUTURE.md](../roadmap/FUTURE.md) |
| MPI | ⬜ Planned | [FUTURE.md](../roadmap/FUTURE.md) |
| GPU | ⬜ Planned | [FUTURE.md](../roadmap/FUTURE.md) |
| JST paper 1 formalization | 🧪 Proposal or scientific review | [JST1](../specifications/JST1/P1-results.json), [README.md](../specifications/JST1/README.md) |
| Euler MUSCL and Burgers SSP array refinement | ✅ Accepted | [U-L1](../specifications/FV1D-unified-results.json), [U-L2](../specifications/FV1D-unified-results.json), [U-L3](../specifications/FV1D-unified-results.json), [U-L4](../specifications/FV1D-unified-results.json), [U-L5](../specifications/FV1D-unified-results.json), [U-L6](../specifications/FV1D-unified-results.json), [U-B1](../specifications/FV1D-unified-results.json), [U-B2](../specifications/FV1D-unified-results.json), [U-B3](../specifications/FV1D-unified-results.json), [FV1D-unified.md](../references/FV1D-unified.md), [Acceptance.md](../reviews/FV1D-U/Acceptance.md), [Contract_Freeze.md](../reviews/FV1D-U/Contract_Freeze.md), [Amendment-1_Freeze.md](../reviews/FV1D-U/Amendment-1_Freeze.md) |
| Euler SSP refinement and shared 1D dispatch | ✅ Accepted | [U-S1](../specifications/FV1D-unified-results.json), [U-S2](../specifications/FV1D-unified-results.json), [U-S3](../specifications/FV1D-unified-results.json), [U-S4](../specifications/FV1D-unified-results.json), [U-I](../specifications/CONTRACTS-C3-uniform-array-archive-bindings.json), [FV1D-unified.md](../references/FV1D-unified.md), [Acceptance.md](../reviews/FV1D-U/Acceptance.md), [Contract_Freeze.md](../reviews/FV1D-U/Contract_Freeze.md) |
| Binary64 prefix bounds for periodic 1D and Cartesian 2D | ✅ Accepted | [MD64-B](../specifications/CONTRACTS-FV-MULTIDIMENSIONAL-results.json), [MD64-E1](../specifications/CONTRACTS-FV-MULTIDIMENSIONAL-results.json), [MD64-E2](../specifications/CONTRACTS-FV-MULTIDIMENSIONAL-results.json), [MD64-RUN](../specifications/CONTRACTS-FV-MULTIDIMENSIONAL-results.json), [md64.md](guides/md64.md) |
| First-order physical entropy on periodic Euler meshes | ✅ Accepted | [MD64-E-ENT](../specifications/CONTRACTS-FV-MULTIDIMENSIONAL-results.json), [md64.md](guides/md64.md) |

## Next architectural steps

- ALE
- AMR
- MPI
- GPU
