# Exact-real invariant-domain block contracts

[Frozen proposal](../specifications/CONTRACTS-BLK-proposal.md) ·
[Independent freeze](../reviews/CONTRACTS/BLK-Contract-Freeze.md) ·
[Independent acceptance](../reviews/CONTRACTS/BLK-Acceptance.md) ·
[Result bindings](../specifications/CONTRACTS-BLK-results.json)

| Result | Lean implementation |
|---|---|
| BLK-LOCAL | [FirstOrder](../CFDLean/Exec/FV/Contracts/Blocks/FirstOrder.lean) reduces the actual kernel scatter to the signed sum on `contrib`. At one cell it cancels the physical-flux terms and writes the update as a convex combination of the old mean and the interface witnesses. |
| BLK-FE | [Interfaces](../CFDLean/Exec/FV/Contracts/Blocks/Interfaces.lean) specifies the model, flux, mesh and boundary obligations. `firstOrder_mem` obtains cancellation from area additivity and closure, then instantiates the local decomposition using the contract rates and the actual face pairs. |
| BLK-TIME | [Tableau](../CFDLean/Exec/FV/Contracts/Blocks/Tableau.lean) checks each Forward Euler guard on the slot read from the interpreter's evaluated prefix. `runTableau_preserves` proves that every computed slot satisfies the invariant. The FE, SSPRK2 and SSPRK3 tableaus have convex blends, and the autonomous SSP guard lemmas recover the exact states in the original stage premises. |
| BLK-PATH | `firstOrderRun_mem` composes the spatial and temporal results. Each executed Forward Euler instruction supplies its own timestep, selected coordinate round trip and occurrence-based CFL. Convexity of the model domain gives preservation under the kernel blend. |
| BLK-INST | [Fluxes](../CFDLean/Exec/FV/Contracts/Blocks/Instances/Fluxes.lean) binds generic bar-state Rusanov, signed upwind, advection and Burgers. [Euler2D](../CFDLean/Exec/FV/Contracts/Blocks/Instances/Euler2D.lean) proves convex strict admissibility and the split witnesses for the actual indexed Rusanov speed. [Geometry](../CFDLean/Exec/FV/Contracts/Blocks/Instances/Geometry.lean) binds the three mesh families and both exterior rules. |
| BLK-RECOVER | [PeriodicLine](../CFDLean/Exec/FV/Contracts/Blocks/Instances/PeriodicLine.lean) reduces the two periodic contributions to opposite unit-area terms, which cancel for any physical flux. The original periodic [Rusanov](../CFDLean/Exec/FV/Contracts/InvariantDomain.lean) and [Euler](../CFDLean/Exec/FV/Contracts/Euler.lean) statements use this reduction. The Euler proof uses split witnesses with half the speed in each weight. The original [periodic SSP statements](../CFDLean/Exec/FV/Contracts/SSP.lean) now apply the generic tableau theorem with their original stage premises. |
| BLK-EXT | [HLL](../CFDLean/Exec/FV/Contracts/Blocks/Extension/HLL.lean) proves the two flux identities for Burgers with an additive projection of the area. The Davis speeds bound the whole interval between the traces, the intermediate state is a convex combination of those traces, and coincident zero speeds give zero transfer. [Paths](../CFDLean/Exec/FV/Contracts/Blocks/Extension/Paths.lean) obtains interval preservation from BLK-PATH on periodic lines, generated periodic grids and fixed indexed meshes, with FE, SSPRK2 and SSPRK3 among the supported tableaus. |

[PeriodicLine](../CFDLean/Exec/FV/Contracts/Blocks/Instances/PeriodicLine.lean) and
[IndexedScatter](../CFDLean/Exec/FV/Contracts/Blocks/Instances/IndexedScatter.lean) relate the existing
periodic gather and indexed face fold to the signed occurrence sum.
The mesh contract depends only on the mesh. The cell index is an argument to the scatter and step
theorems, and the same contribution set is used for any valid index of that mesh.
`cellRateSums_eq_contrib` relates the executable rate reduction to the formal contribution sum.

[IndexedEuler](../CFDLean/Exec/FV/Contracts/Blocks/Instances/IndexedEuler.lean) binds the shared Forward
Euler theorem to the indexed step with fixed admissible data or copied owner means. The first-order lift
returns the owner mean under the selected round trip. The signed occurrence sum coincides with the fixed
mesh closure. The generated grid inherits that closure and positive measures from the periodic 2D
balance proof. The two indexed SSP corollaries use the CFL on each actual Forward Euler input in the
pure interpreter.

The Euler rate bound uses half the maximum endpoint wave speed per occurrence. Each split witness
stays strictly admissible for `γ > 1` because its density is positive and the correction to the scaled
internal energy is strictly smaller than that energy. A zero area gives zero speed and transfer.

The [first-order replay](../benchmarks/ReviewCases/BlockFirstOrder.lean) uses exact rationals with the
production indexed and generic kernels. It checks the accepted and rejected triangle timesteps,
the reversed normal with a valid CFL, and the repeated-face counterexample.
The [negative-blend replay](../benchmarks/ReviewCases/BlockTime.lean) checks that the actual tableau
leaves the admissible interval even though its Forward Euler result lies inside it.
Run `lake build +ReviewCases.BlockControls` with the pinned toolchain.
The [indexed Euler replay](../benchmarks/ReviewCases/BlockEuler.lean) verifies the owner-data selector
against the driver. On two cells at `dt = 3/8`, the split CFL factors `(3/4, 9/16)` are valid
and the bar CFL factors `(3/2, 9/8)` exceed one. The step moves the densities from `(1, 4)`
to `(17/8, 23/8)` while both pressures stay positive.
The [independent rational oracle](../benchmarks/ReviewCases/blk_invariant_oracle.py) computes all seven
controls. Integration CI runs it and evaluates the HLL extension diff using the
[scope check](../.github/scripts/check_blk_extension.py) from the PR's `develop` base.

The HLL control (d) runs the existing periodic Forward Euler kernel on `(2, 2, 1)` with unit width
and `dt = 1/8`. Forcing signal speeds `(1, 2)` gives `33/16` in the second cell, outside `[1, 2]`.
Control (g) compares the actual real transfers on traces `(1, 2)` at unit area. HLL gives `1/2`
and Rusanov gives `1/4`. Run `lake build +CFDLean.Exec.FV.Contracts.Blocks.Extension.Paths`
to check the extension proofs and these two controls.
