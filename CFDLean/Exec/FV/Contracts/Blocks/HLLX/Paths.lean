import CFDLean.Exec.FV.Contracts.Blocks.Extension.Paths
import CFDLean.Exec.FV.Contracts.Blocks.HLLX.Refinement

noncomputable section

open scoped BigOperators

namespace CFDLean.Exec.FV.Contracts.Blocks.HLLX

open Instances.BurgersHLL

/-- An area-weighted face rate is normalized by the cell measure exactly once. -/
theorem cellRates_eq_sum {m : Mesh ℝ} (indices : CellIndex m)
    (coefficient : m.Face → ℝ) (cell : m.Cell) :
    (cellRates indices 1 coefficient)[indices.slot cell] =
      (∑ k ∈ contrib m cell, coefficient k.face) / m.measure cell := by
  rw [cellRates_get, cellRateSums_eq_contrib, one_mul, indices.cell_at_slot]

section PeriodicLine

variable {n : ℕ} (width : Fin n → ℝ) (area : ℝ)

local notation "lineModel" => (Instances.burgers (α := ℝ))
local notation "lineMesh" => Periodic1D.mesh width area
local notation "lineCells" => Periodic1D.cellIndex width area
local notation "lineSides" => Periodic1D.incidenceIndex width area
local notation "lineStencil" => (fun c : Fin n => #[c])
local notation "lineFlux" => transfer (line (α := ℝ))
local notation "lineRate" => rate (line (α := ℝ))
local notation "coordinates" => scalarComponents ℝ

theorem periodicLine_mem {lo hi : ℝ} (positive : ∀ c, 0 < width c)
    (tab : ShuOsherTableau ℝ) (contract : TimeContract tab) (stageTime : ℝ → ℝ → ℝ → ℝ)
    (time dt : ℝ) (initial : Fin n → ℝ) (old : ∀ c, initial c ∈ Set.Icc lo hi)
    (guards : FirstOrderStageSafety lineModel coordinates lineStencil lineCells lineSides lineFlux
      ownerExterior lineRate tab stageTime time dt initial) :
    ∀ c, firstOrderRun lineModel coordinates lineStencil lineCells lineSides lineFlux
      ownerExterior tab stageTime time dt initial c ∈ Set.Icc lo hi := by
  simp only [line_refines.1, line_refines.2] at guards ⊢
  exact burgersHLL_periodicLine_mem width area positive tab contract stageTime time dt initial old guards

end PeriodicLine

section Indexed

variable {n ni nb : ℕ} (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)

local notation "diagonalModel" => (Instances.burgersDiagonal (α := ℝ))
local notation "indexedMesh" => Indexed2D.mesh records topology
local notation "indexedCells" => Indexed2D.cellIndex records topology
local notation "indexedSides" => Indexed2D.incidenceIndex records topology
local notation "indexedStencil" => (fun c : Fin n => #[c])
local notation "diagonalFlux" => transfer (diagonal (α := ℝ))
local notation "diagonalRate" => rate (diagonal (α := ℝ))
local notation "coordinates" => scalarComponents ℝ

theorem indexed_mem {lo hi : ℝ} (positive : ∀ c : Fin n, 0 < records.volume[c])
    (closed : IndexedClosure records) (exterior : ExteriorTrace ℝ indexedMesh ℝ)
    (boundary : BoundaryContract (m := indexedMesh) (T := ℝ) exterior (Set.Icc lo hi))
    (tab : ShuOsherTableau ℝ) (contract : TimeContract tab) (stageTime : ℝ → ℝ → ℝ → ℝ)
    (time dt : ℝ) (initial : Fin n → ℝ) (old : ∀ c, initial c ∈ Set.Icc lo hi)
    (guards : FirstOrderStageSafety diagonalModel coordinates indexedStencil indexedCells indexedSides
      diagonalFlux exterior diagonalRate tab stageTime time dt initial) :
    ∀ c, firstOrderRun diagonalModel coordinates indexedStencil indexedCells indexedSides diagonalFlux
      exterior tab stageTime time dt initial c ∈ Set.Icc lo hi := by
  simp only [diagonal_refines.1, diagonal_refines.2] at guards ⊢
  exact burgersHLL_indexed_mem records topology positive closed exterior boundary tab contract stageTime time dt initial old guards

end Indexed

section PeriodicGrid

variable {N : ℕ} (h : 2 ≤ N) (shear : ℝ)

local notation "gridRecords" => Mesh2D.Periodic.Generated.mesh (Mesh2D.Periodic.generate h (fun n => (n : ℝ)) shear)
local notation "gridTopology" => Periodic2D.generatedTopology N (fun i => (i : ℝ)) shear
local notation "gridMesh" => Indexed2D.mesh gridRecords gridTopology
local notation "gridCells" => Indexed2D.cellIndex gridRecords gridTopology
local notation "gridSides" => Indexed2D.incidenceIndex gridRecords gridTopology
local notation "gridStencil" => (fun c : Fin (N * N) => #[c])
local notation "diagonalModel" => (Instances.burgersDiagonal (α := ℝ))
local notation "diagonalFlux" => transfer (diagonal (α := ℝ))
local notation "diagonalRate" => rate (diagonal (α := ℝ))
local notation "coordinates" => scalarComponents ℝ

/-- The executable generated records use the measures and oriented areas of the real grid. -/
theorem generated_measures :
    let q : ℝ := 1 / (N : ℝ)
    (∀ c : Fin (N * N), (gridRecords).volume[c] = q * q) ∧
    (∀ f : Fin (2 * (N * N)), (gridRecords).interior[f].area =
      if ((CFDLean.PeriodicMesh2D.faceIndex N).symm f).1 = 0 then (q, -(shear * q)) else (0, q)) := by
  dsimp only
  constructor
  · intro c
    simp [Mesh2D.Periodic.generate]
  · intro f
    cases direction : (CFDLean.PeriodicMesh2D.faceIndex N).symm f with
    | mk d k => simp [Mesh2D.Periodic.generate, direction]

theorem periodicGrid_mem {lo hi : ℝ}
    (tab : ShuOsherTableau ℝ) (contract : TimeContract tab) (stageTime : ℝ → ℝ → ℝ → ℝ)
    (time dt : ℝ) (initial : Fin (N * N) → ℝ) (old : ∀ c, initial c ∈ Set.Icc lo hi)
    (guards : FirstOrderStageSafety diagonalModel coordinates gridStencil gridCells gridSides diagonalFlux
      ownerExterior diagonalRate tab stageTime time dt initial) :
    ∀ c, firstOrderRun diagonalModel coordinates gridStencil gridCells gridSides diagonalFlux ownerExterior
      tab stageTime time dt initial c ∈ Set.Icc lo hi := by
  simp only [diagonal_refines.1, diagonal_refines.2] at guards ⊢
  exact burgersHLL_periodicGrid_mem h shear tab contract stageTime time dt initial old guards

end PeriodicGrid

end CFDLean.Exec.FV.Contracts.Blocks.HLLX
