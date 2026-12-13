# Exact-real invariant-domain block contracts

[Frozen proposal](../specifications/CONTRACTS-BLK-proposal.md) ·
[Independent freeze](../reviews/CONTRACTS/BLK-Contract-Freeze.md) ·
[Result bindings](../specifications/CONTRACTS-BLK-results.json)

| Result | Lean implementation |
|---|---|
| BLK-LOCAL | [FirstOrder](../CFDLean/Exec/FV/Contracts/Blocks/FirstOrder.lean) reduces the actual kernel scatter to the signed sum on `contrib`. At one cell it cancels the physical-flux terms and writes the update as a convex combination of the old mean and the interface witnesses. |
| BLK-FE | [Interfaces](../CFDLean/Exec/FV/Contracts/Blocks/Interfaces.lean) specifies the model, flux, mesh and boundary obligations. `firstOrder_mem` obtains cancellation from area additivity and closure, then instantiates the local decomposition using the contract rates and the actual face pairs. |
| BLK-RECOVER | [PeriodicLine](../CFDLean/Exec/FV/Contracts/Blocks/Instances/PeriodicLine.lean) reduces the two periodic contributions to opposite unit-area terms, which cancel for any physical flux. The original periodic [Rusanov](../CFDLean/Exec/FV/Contracts/InvariantDomain.lean) and [Euler](../CFDLean/Exec/FV/Contracts/Euler.lean) statements use this reduction. The Euler proof uses the split witnesses with half the speed in each weight. |

[PeriodicLine](../CFDLean/Exec/FV/Contracts/Blocks/Instances/PeriodicLine.lean) and
[IndexedScatter](../CFDLean/Exec/FV/Contracts/Blocks/Instances/IndexedScatter.lean) relate the existing
periodic gather and indexed face fold to the signed occurrence sum.
The mesh contract depends only on the mesh. The cell index is an argument to the scatter and step
theorems, and the same contribution set is used for any valid index of that mesh.
`cellRateSums_eq_contrib` relates the executable rate reduction to the formal contribution sum.

The [first-order replay](../benchmarks/ReviewCases/BlockFirstOrder.lean) uses exact rationals with the
production indexed and generic kernels. It checks the accepted and rejected triangle timesteps,
the reversed normal with a valid CFL, and the repeated-face counterexample.
Run `lake build +ReviewCases.BlockFirstOrder` with the pinned toolchain.
The third PR will add the independent rational oracle for all seven controls, before the HLL extension exercises its scope guard.
