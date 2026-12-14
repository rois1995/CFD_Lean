# Exact-real invariant-domain block contracts

[Frozen proposal](../specifications/CONTRACTS-BLK-proposal.md) ·
[Independent freeze](../reviews/CONTRACTS/BLK-Contract-Freeze.md) ·
[Result bindings](../specifications/CONTRACTS-BLK-results.json)

| Result | Lean implementation |
|---|---|
| BLK-LOCAL | [FirstOrder](../CFDLean/Exec/FV/Contracts/Blocks/FirstOrder.lean) reduces the actual kernel scatter to the signed sum on `contrib`. At one cell it cancels the physical-flux terms and writes the update as a convex combination of the old mean and the interface witnesses. |
| BLK-FE | [Interfaces](../CFDLean/Exec/FV/Contracts/Blocks/Interfaces.lean) specifies the model, flux, mesh and boundary obligations. `firstOrder_mem` obtains cancellation from area additivity and closure, then instantiates the local decomposition using the contract rates and the actual face pairs. |
| BLK-TIME | [Tableau](../CFDLean/Exec/FV/Contracts/Blocks/Tableau.lean) checks each Forward Euler guard on the slot read from the interpreter's evaluated prefix. `runTableau_preserves` proves that every computed slot satisfies the invariant. The FE, SSPRK2 and SSPRK3 tableaus have convex blends, and the autonomous SSP guard lemmas recover the exact states in the original stage premises. |
| BLK-PATH | `firstOrderRun_mem` composes the spatial and temporal results. Each executed Forward Euler instruction supplies its own timestep, selected coordinate round trip and occurrence-based CFL. Convexity of the model domain gives preservation under the kernel blend. |
| BLK-RECOVER | [PeriodicLine](../CFDLean/Exec/FV/Contracts/Blocks/Instances/PeriodicLine.lean) reduces the two periodic contributions to opposite unit-area terms, which cancel for any physical flux. The original periodic [Rusanov](../CFDLean/Exec/FV/Contracts/InvariantDomain.lean) and [Euler](../CFDLean/Exec/FV/Contracts/Euler.lean) statements use this reduction. The Euler proof uses split witnesses with half the speed in each weight. The original [periodic SSP statements](../CFDLean/Exec/FV/Contracts/SSP.lean) now apply the generic tableau theorem with their original stage premises. |

[PeriodicLine](../CFDLean/Exec/FV/Contracts/Blocks/Instances/PeriodicLine.lean) and
[IndexedScatter](../CFDLean/Exec/FV/Contracts/Blocks/Instances/IndexedScatter.lean) relate the existing
periodic gather and indexed face fold to the signed occurrence sum.
The mesh contract depends only on the mesh. The cell index is an argument to the scatter and step
theorems, and the same contribution set is used for any valid index of that mesh.
`cellRateSums_eq_contrib` relates the executable rate reduction to the formal contribution sum.

The [first-order replay](../benchmarks/ReviewCases/BlockFirstOrder.lean) uses exact rationals with the
production indexed and generic kernels. It checks the accepted and rejected triangle timesteps,
the reversed normal with a valid CFL, and the repeated-face counterexample.
The [negative-blend replay](../benchmarks/ReviewCases/BlockTime.lean) checks that the actual tableau
leaves the admissible interval even though its Forward Euler result lies inside it.
Run `lake build +ReviewCases.BlockControls` with the pinned toolchain.
The third PR will add the independent rational oracle for all seven controls, before the HLL extension exercises its scope guard.
