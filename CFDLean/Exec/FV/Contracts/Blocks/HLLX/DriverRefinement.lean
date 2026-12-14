import CFDLean.Exec.FV.Contracts.Blocks.HLLX.Paths

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks.HLLX

open Instances.BurgersHLL in
/-- The canonical periodic stored update computes the contracted real FE step. -/
theorem periodic_line_step_eq {n : ℕ} (width : Fin n → ℝ) (time dt : ℝ) (u : Fin n → ℝ) :
    (Internal.advanceIndexedProfile .canonical width 1 Instances.burgers (scalarComponents ℝ)
      firstOrder (fun i => #[i]) (transfer line) time dt u).get =
    firstOrderStep Instances.burgers (scalarComponents ℝ) (fun i => #[i]) (Periodic1D.cellIndex width 1)
      (Periodic1D.incidenceIndex width 1) (transfer line) ownerExterior time dt u := by
  rw [Periodic1D.advanceIndexedProfile_get_with]
  have exterior : (fun (_ : ℝ) _ (tag : (Periodic1D.mesh width 1).BoundaryTag) (_ : ℝ) => nomatch tag) =
      (ownerExterior (m := Periodic1D.mesh width 1) : ExteriorTrace ℝ (Periodic1D.mesh width 1) ℝ) := by
    funext time face tag
    exact nomatch tag
  unfold Internal.periodicOperator firstOrderStep
  rw [← exterior]
  rfl

open Instances.BurgersHLL in
/-- Empty indexed exterior data and the periodic owner exterior give the same generated-grid FE step. -/
theorem periodic_grid_step_eq {N : ℕ} (h : 2 ≤ N) (shear time dt : ℝ)
    (u : Mesh2D.Values ℝ (N * N)) :
    let records := (Mesh2D.Periodic.generate h (fun n => (n : ℝ)) shear).mesh
    let topology := Periodic2D.generatedTopology N (fun n => (n : ℝ)) shear
    let model := Instances.burgersDiagonal (α := ℝ)
    let flux := transfer (diagonal (α := ℝ))
    (Fixed2D.firstOrderStep records topology model (scalarComponents ℝ) flux 1 dt u
      (Vector.ofFn Fin.elim0)).1.get =
    firstOrderStep model (scalarComponents ℝ) (fun i => #[i]) (Indexed2D.cellIndex records topology)
      (Indexed2D.incidenceIndex records topology) flux ownerExterior time dt u.get := by
  let records := (Mesh2D.Periodic.generate h (fun n => (n : ℝ)) shear).mesh
  let topology := Periodic2D.generatedTopology N (fun n => (n : ℝ)) shear
  let empty : Mesh2D.Values ℝ 0 := Vector.ofFn Fin.elim0
  have exterior : fixedExterior (m := Indexed2D.mesh records topology) (T := ℝ) empty.get =
      ownerExterior := by
    funext time face tag
    exact Fin.elim0 tag
  dsimp only
  rw [← indexed_firstOrderStep_eq records topology Instances.burgersDiagonal (scalarComponents ℝ)
    (transfer diagonal) time dt u empty, exterior]

/-- The autonomous driver uses zero offsets and the same convex SSP blends. -/
theorem driver_tableaux_contract :
    TimeContract (feTableau (α := ℝ)) ∧ TimeContract (ssprk2Tableau (0 : ℝ)) ∧
      TimeContract (ssprk3Tableau (0 : ℝ)) := by
  refine ⟨fe_timeContract, ⟨?_⟩, ⟨?_⟩⟩
  · intro label
    have convex := ssprk2_timeContract.convexBlends label
    fin_cases label <;> exact convex
  · intro label
    have convex := ssprk3_timeContract.convexBlends label
    fin_cases label <;> exact convex

/-- Array storage in the 2D driver reads the same pointwise blend as the real interpreter. -/
theorem periodic_grid_blend_eq {N : ℕ} (h : 2 ≤ N) (shear a b : ℝ)
    (u v : Fin (N * N) → ℝ) (cell : Fin (N * N)) :
    let records := (Mesh2D.Periodic.generate h (fun n => (n : ℝ)) shear).mesh
    let mesh := Indexed2D.mesh records (Periodic2D.generatedTopology N (fun n => (n : ℝ)) shear)
    let model := Instances.burgersDiagonal (α := ℝ)
    (Array.zipWith (fun x y => model.add (model.scale a x) (model.scale b y))
      (Array.ofFn u) (Array.ofFn v))[cell.val]? = some (blend (m := mesh) model a u b v cell) := by
  simp [cell.isLt, blend]

open Mesh2D (Values)

variable {n ni nb : ℕ} (records : Mesh2D.Mesh ℝ n ni nb)
variable (topology : Indexed2D.Topology ℝ n ni nb)
local notation "mesh" => Indexed2D.mesh records topology
local notation "cells" => Indexed2D.cellIndex records topology
local notation "sides" => Indexed2D.incidenceIndex records topology
local notation "model" => Instances.burgersDiagonal (α := ℝ)
local notation "coords" => scalarComponents ℝ
local notation "stencil" => (fun i : Fin n => #[i])
local notation "flux" => Instances.burgersDiagonalTransfer (α := ℝ)

theorem diagonal_checkedRate_eq (area : (mesh).Area) (left right : ℝ) :
    diagonalFaceRate (m := mesh) model (fun _ => true) area left right =
      some ((model).speed area left right) := by
  change (if !true || !true || decide (|(area.1+area.2)| * max |left| |left| < 0) ||
      decide (|(area.1+area.2)| * max |right| |right| < 0)
    then none else some (max (|(area.1+area.2)| * max |left| |left|)
      (|(area.1+area.2)| * max |right| |right|))) = some (|(area.1+area.2)| * max |left| |right|)
  rw [max_self, max_self]
  simp [not_lt.mpr (mul_nonneg (abs_nonneg (area.1+area.2)) (abs_nonneg left)),
    not_lt.mpr (mul_nonneg (abs_nonneg (area.1+area.2)) (abs_nonneg right)),
    mul_max_of_nonneg _ _ (abs_nonneg (area.1+area.2))]

theorem indexed_rusanov_mem {lo hi : ℝ} (positive : ∀ c : Fin n, 0 < records.volume[c])
    (closed : IndexedClosure records) (time dt : ℝ) (initial : Values ℝ n) (ext : Values ℝ nb)
    (old : ∀ c, initial.get c ∈ Set.Icc lo hi) (boundary : ∀ b, ext.get b ∈ Set.Icc lo hi)
    (nonneg : 0 ≤ dt)
    (cfl : FirstOrderCFL model coords stencil cells sides (fixedExterior ext.get)
      (fun a l r => (diagonalFaceRate (m := mesh) model (fun _ => true) a l r).getD 0)
      time dt initial.get) :
    ∀ c, (Fixed2D.firstOrderStep records topology model coords flux 1 dt initial ext).1.get c ∈
      Set.Icc lo hi := by
  simp only [diagonal_checkedRate_eq records topology, Option.getD_some] at cfl
  have guards : FirstOrderStageSafety model coords stencil cells sides flux (fixedExterior ext.get)
      ((model).speed) feTableau (fun t _ _ => t) time dt initial.get := by
    intro label
    fin_cases label
    intro offset input instruction
    cases instruction
    exact ⟨nonneg, fun _ => rfl, cfl⟩
  have stay := firstOrderRun_mem (m := mesh) model coords stencil cells sides flux
    (fixedExterior ext.get) (burgers2D_modelContract lo hi) (burgers2D_fluxContract lo hi)
    (indexed_meshContract records topology positive closed)
    (fixedExterior_contract (m := mesh) (T := ℝ) (K := Set.Icc lo hi) ext.get boundary)
    feTableau fe_timeContract (fun t _ _ => t) time dt initial.get old guards
  rw [← indexed_firstOrderStep_eq records topology model coords flux time dt initial ext]
  exact stay

end CFDLean.Exec.FV.Contracts.Blocks.HLLX
