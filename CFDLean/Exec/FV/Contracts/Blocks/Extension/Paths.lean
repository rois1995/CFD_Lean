import CFDLean.Exec.FV.Contracts.Blocks.Extension.HLL
import CFDLean.Exec.FV.Contracts.Blocks.Instances.Geometry
import CFDLean.Exec.FV.Contracts.Blocks.Tableau

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

section ContractedPath

variable {m : Mesh ℝ} [AddCommGroup m.Area]
variable (projection : m.Area →+ ℝ) (model : Model ℝ m.Area ℝ)
variable (components : Components ℝ ℝ) (stencil : m.Cell → Array m.Cell)
variable (cells : CellIndex m) (incidences : IncidenceIndex m) (exterior : ExteriorTrace ℝ m ℝ)

theorem burgersHLL_run_mem {lo hi : ℝ} (state : ModelContract model (Set.Icc lo hi))
    (physical : ∀ a u, model.flux a u = projection a * Scalar.burgersFlux u)
    (geometry : MeshContract m) (boundary : BoundaryContract exterior (Set.Icc lo hi))
    (tab : ShuOsherTableau ℝ) (contract : TimeContract tab) (stageTime : ℝ → ℝ → ℝ → ℝ)
    (time dt : ℝ) (initial : CellField m ℝ) (old : ∀ c, initial c ∈ Set.Icc lo hi)
    (guards : FirstOrderStageSafety model components stencil cells incidences (burgersHLL projection)
      exterior (burgersHLLRate projection) tab stageTime time dt initial) :
    ∀ c, firstOrderRun model components stencil cells incidences (burgersHLL projection)
      exterior tab stageTime time dt initial c ∈ Set.Icc lo hi :=
  firstOrderRun_mem (m := m) model components stencil cells incidences (burgersHLL projection) exterior
    state (burgersHLL_fluxContract projection model physical lo hi) geometry boundary tab contract
    stageTime time dt initial old guards

end ContractedPath

/-- Every mesh corollary below accepts FE, SSPRK2 and SSPRK3 through this witness. -/
theorem burgersHLL_standardTableau_contract (tab : ShuOsherTableau ℝ)
    (standard : tab = feTableau ∨ tab = ssprk2Tableau 1 ∨ tab = ssprk3Tableau 1) :
    TimeContract tab := by
  rcases standard with rfl | rfl | rfl
  · exact fe_timeContract
  · exact ssprk2_timeContract
  · exact ssprk3_timeContract

section PeriodicLine

variable {n : ℕ} (width : Fin n → ℝ) (area : ℝ)

local notation "lineModel" => (Instances.burgers (α := ℝ))
local notation "lineMesh" => Periodic1D.mesh width area
local notation "lineCells" => Periodic1D.cellIndex width area
local notation "lineSides" => Periodic1D.incidenceIndex width area
local notation "lineStencil" => (fun c : Fin n => #[c])
local notation "lineFlux" => burgersHLL lineBurgersProjection
local notation "lineRate" => burgersHLLRate lineBurgersProjection
local notation "coordinates" => scalarComponents ℝ

theorem burgersHLL_periodicLine_mem {lo hi : ℝ} (positive : ∀ c, 0 < width c)
    (tab : ShuOsherTableau ℝ) (contract : TimeContract tab) (stageTime : ℝ → ℝ → ℝ → ℝ)
    (time dt : ℝ) (initial : Fin n → ℝ) (old : ∀ c, initial c ∈ Set.Icc lo hi)
    (guards : FirstOrderStageSafety lineModel coordinates lineStencil lineCells lineSides lineFlux
      ownerExterior lineRate tab stageTime time dt initial) :
    ∀ c, firstOrderRun lineModel coordinates lineStencil lineCells lineSides lineFlux
      ownerExterior tab stageTime time dt initial c ∈ Set.Icc lo hi :=
  burgersHLL_run_mem (m := lineMesh) lineBurgersProjection lineModel coordinates lineStencil
    lineCells lineSides ownerExterior (burgers_modelContract lo hi) (fun _ _ => rfl)
    (periodic1D_meshContract width area positive) (ownerExterior_contract (m := lineMesh) (Set.Icc lo hi))
    tab contract stageTime time dt initial old guards

end PeriodicLine

section Indexed

variable {n ni nb : ℕ} (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)

local notation "diagonalModel" => (Instances.burgersDiagonal (α := ℝ))
local notation "indexedMesh" => Indexed2D.mesh records topology
local notation "indexedCells" => Indexed2D.cellIndex records topology
local notation "indexedSides" => Indexed2D.incidenceIndex records topology
local notation "indexedStencil" => (fun c : Fin n => #[c])
local notation "diagonalFlux" => burgersHLL diagonalBurgersProjection
local notation "diagonalRate" => burgersHLLRate diagonalBurgersProjection
local notation "coordinates" => scalarComponents ℝ

theorem burgersHLL_indexed_mem {lo hi : ℝ} (positive : ∀ c : Fin n, 0 < records.volume[c])
    (closed : IndexedClosure records) (exterior : ExteriorTrace ℝ indexedMesh ℝ)
    (boundary : BoundaryContract (m := indexedMesh) (T := ℝ) exterior (Set.Icc lo hi))
    (tab : ShuOsherTableau ℝ) (contract : TimeContract tab) (stageTime : ℝ → ℝ → ℝ → ℝ)
    (time dt : ℝ) (initial : Fin n → ℝ) (old : ∀ c, initial c ∈ Set.Icc lo hi)
    (guards : FirstOrderStageSafety diagonalModel coordinates indexedStencil indexedCells indexedSides
      diagonalFlux exterior diagonalRate tab stageTime time dt initial) :
    ∀ c, firstOrderRun diagonalModel coordinates indexedStencil indexedCells indexedSides diagonalFlux
      exterior tab stageTime time dt initial c ∈ Set.Icc lo hi :=
  burgersHLL_run_mem (m := indexedMesh) diagonalBurgersProjection diagonalModel coordinates indexedStencil
    indexedCells indexedSides exterior (burgers2D_modelContract lo hi) (fun _ _ => rfl)
    (indexed_meshContract records topology positive closed) boundary tab contract stageTime time dt initial old guards

end Indexed

section PeriodicGrid

variable {N : ℕ} (h : 2 ≤ N) (shear : ℝ)

local notation "gridRecords" => Mesh2D.PeriodicMUSCL.realMesh h shear
local notation "gridTopology" => Periodic2D.generatedTopology N (fun i => (i : ℝ)) shear
local notation "gridMesh" => Indexed2D.mesh gridRecords gridTopology
local notation "gridCells" => Indexed2D.cellIndex gridRecords gridTopology
local notation "gridSides" => Indexed2D.incidenceIndex gridRecords gridTopology
local notation "gridStencil" => (fun c : Fin (N * N) => #[c])
local notation "diagonalModel" => (Instances.burgersDiagonal (α := ℝ))
local notation "diagonalFlux" => burgersHLL diagonalBurgersProjection
local notation "diagonalRate" => burgersHLLRate diagonalBurgersProjection
local notation "coordinates" => scalarComponents ℝ

theorem burgersHLL_periodicGrid_mem {lo hi : ℝ}
    (tab : ShuOsherTableau ℝ) (contract : TimeContract tab) (stageTime : ℝ → ℝ → ℝ → ℝ)
    (time dt : ℝ) (initial : Fin (N * N) → ℝ) (old : ∀ c, initial c ∈ Set.Icc lo hi)
    (guards : FirstOrderStageSafety diagonalModel coordinates gridStencil gridCells gridSides diagonalFlux
      ownerExterior diagonalRate tab stageTime time dt initial) :
    ∀ c, firstOrderRun diagonalModel coordinates gridStencil gridCells gridSides diagonalFlux ownerExterior
      tab stageTime time dt initial c ∈ Set.Icc lo hi :=
  burgersHLL_run_mem (m := gridMesh) diagonalBurgersProjection diagonalModel coordinates gridStencil
    gridCells gridSides ownerExterior (burgers2D_modelContract lo hi) (fun _ _ => rfl)
    (generatedPeriodic2D_meshContract h shear) (ownerExterior_contract (m := gridMesh) (Set.Icc lo hi))
    tab contract stageTime time dt initial old guards

end PeriodicGrid

end CFDLean.Exec.FV.Contracts.Blocks
