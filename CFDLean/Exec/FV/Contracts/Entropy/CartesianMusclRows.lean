import CFDLean.Exec.FV.Contracts.Entropy.CartesianWenoBalance
import CFDLean.Exec.FV.Contracts.Multidimensional.BurgersSpatial

/-! The exact directional van Leer traces of a row-repeated Cartesian state. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Entropy.Cartesian

open CFDLean.PeriodicMesh2D (Cell cellIndex faceIndex)
open Multidimensional (stageTraces_scalar)

variable {n : ℕ}

private theorem row_value (u : Fin n → ℝ) (cell : Cell n) :
    (repeatRow u).get (cellIndex n cell) = u cell.2 := by
  change (repeatRow u)[(cellIndex n cell).val] = u cell.2
  simp [repeatRow]

def rowMusclEndpoint (u : Fin n → ℝ) (c : Fin n) (side : Bool) : ℝ :=
  let center := u c
  let change := limiterSlope .vanLeer (center - u (prevIdx c)) (u (nextIdx c) - center) / Scalar.two
  if side then center - change else center + change

/-- A face normal to x uses exactly the 1D van Leer slope. -/
theorem muscl_repeatRow_x (h : 2 ≤ n) (u : Fin n → ℝ) (row col : Fin n)
    (face : Cell n) (side : Bool) :
    Reconstruction2D.directional (grid h) (topology n) .vanLeer (repeatRow u).get
      (cellIndex n (row, col)) (.inl (faceIndex n (0, face), side)) = rowMusclEndpoint u col side := by
  simp [Reconstruction2D.directional, Reconstruction2D.directionalNeighbors, row_value, rowMusclEndpoint]

/-- Every y-directed stencil is constant and returns its owner value. -/
theorem muscl_repeatRow_y (h : 2 ≤ n) (u : Fin n → ℝ) (row col : Fin n)
    (face : Cell n) (side : Bool) :
    Reconstruction2D.directional (grid h) (topology n) .vanLeer (repeatRow u).get
      (cellIndex n (row, col)) (.inl (faceIndex n (1, face), side)) = u col := by
  simp [Reconstruction2D.directional, Reconstruction2D.directionalNeighbors, row_value, limiterSlope, ScalarSign.isPos]

private def rowReconstruction (h : 2 ≤ n) (muscl : Bool) :
    ScalarReconstruction (Indexed2D.mesh (grid h) (topology n)) :=
  if muscl then Reconstruction2D.directional (grid h) (topology n) .vanLeer else firstOrder

private def rowFirstOrMusclTransfers (h : 2 ≤ n) (muscl : Bool) (u : Fin n → ℝ) :=
  (Fixed2D.faceArrays (grid h) (topology n) Periodic2D.burgersTransfer
    (Periodic2D.stageTraces (grid h) (topology n) (Mesh2D.PeriodicMUSCL.realSeam h 0)
      Periodic2D.burgersModel (rowReconstruction h muscl) (repeatRow u))
    (Vector.ofFn Fin.elim0)).1

def rowFirstOrMusclTransfer (muscl : Bool) (u : Fin n → ℝ) (col : Fin n) : ℝ :=
  if muscl then Burgers.Rusanov.eval (rowMusclEndpoint u col false) (rowMusclEndpoint u (finRotate n col) true)
  else Burgers.Rusanov.eval (u col) (u (finRotate n col))

private theorem axisTransfer (h : 2 ≤ n) (d : Fin 2) (c : Cell n) (l r : ℝ) :
    Periodic2D.burgersTransfer (grid h).interior[(faceIndex n (d, c)).val].area l r =
      (1 : ℝ) / n * Burgers.Rusanov.eval l r := by
  have ha : (grid h).interior[(faceIndex n (d, c)).val].area.1 +
      (grid h).interior[(faceIndex n (d, c)).val].area.2 = (1 : ℝ) / n := by
    rw [areaOf]
    split <;> simp
  rw [Periodic2D.burgersTransfer, Instances.burgersDiagonalTransfer_apply, ha]
  have hq : (0 : ℝ) ≤ (1 : ℝ) / n := by positivity
  change _ - (abs ((1 : ℝ) / n) * max (abs l) (abs r) / 2) * (r - l) = _
  rw [abs_of_nonneg hq]
  simp only [Burgers.Rusanov.eval, Burgers.Rusanov.waveSpeed, Burgers.physicalFlux,
    Scalar.burgersFlux, Scalar.two]
  ring

private theorem rowTransfer_reads (h : 2 ≤ n) (muscl : Bool) (u : Fin n → ℝ) (d : Fin 2) (c : Cell n) :
    (rowFirstOrMusclTransfers h muscl u)[(faceIndex n (d, c)).val] =
      (1 : ℝ) / n * Burgers.Rusanov.eval
        (rowReconstruction h muscl (repeatRow u).get (cellIndex n c) (.inl (faceIndex n (d, c), false)))
        (rowReconstruction h muscl (repeatRow u).get (cellIndex n (PeriodicMesh2D.neighbor d c))
          (.inl (faceIndex n (d, c), true))) := by
  have owner : (grid h).interior[(faceIndex n (d, c)).val].owner = cellIndex n c := ownerOf h d c
  have head : (grid h).interior[(faceIndex n (d, c)).val].neighbor =
      cellIndex n (PeriodicMesh2D.neighbor d c) := neighborOf h d c
  simp only [rowFirstOrMusclTransfers, Fixed2D.faceArrays, Vector.getElem_ofFn]
  let f := faceIndex n (d, c)
  let t := Periodic2D.stageTraces (grid h) (topology n) (Mesh2D.PeriodicMUSCL.realSeam h 0)
    Periodic2D.burgersModel (rowReconstruction h muscl) (repeatRow u)
  change Periodic2D.burgersTransfer (grid h).interior[f.val].area
    (t (.inl (f, false))) (t (.inl (f, true))) = _
  rw [axisTransfer h d c]
  unfold t
  rw [stageTraces_scalar, stageTraces_scalar]
  simp [Indexed2D.incidentCell, Fin.getElem_fin, owner, head, f]

private theorem rowTransfer_x (h : 2 ≤ n) (muscl : Bool) (u : Fin n → ℝ) (row col : Fin n) :
    (rowFirstOrMusclTransfers h muscl u)[(faceIndex n (0, row, col)).val] =
      (1 : ℝ) / n * rowFirstOrMusclTransfer muscl u col := by
  rw [rowTransfer_reads]
  have next : PeriodicMesh2D.neighbor (0 : Fin 2) (row, col) = (row, finRotate n col) := by
    simp [PeriodicMesh2D.neighbor]
  rw [next]
  cases muscl
  · simp [rowReconstruction, rowFirstOrMusclTransfer, firstOrder, row_value]
  · simp [rowReconstruction, rowFirstOrMusclTransfer, muscl_repeatRow_x]

private theorem rowTransfer_y (h : 2 ≤ n) (muscl : Bool) (u : Fin n → ℝ) (row other col : Fin n) :
    (rowFirstOrMusclTransfers h muscl u)[(faceIndex n (1, row, col)).val] =
      (rowFirstOrMusclTransfers h muscl u)[(faceIndex n (1, other, col)).val] := by
  rw [rowTransfer_reads, rowTransfer_reads]
  have next (a : Fin n) : PeriodicMesh2D.neighbor (1 : Fin 2) (a, col) = (finRotate n a, col) := by
    simp [PeriodicMesh2D.neighbor]
  rw [next, next]
  cases muscl
  · simp [rowReconstruction, firstOrder, row_value]
  · simp [rowReconstruction, muscl_repeatRow_y]

/-- First-order and directional van Leer advances reduce to their 1D actions on row-repeated states. -/
theorem firstOrMuscl_repeatRow_advance (h : 2 ≤ n) (muscl : Bool) (u : Fin n → ℝ) (dt : ℝ)
    (row col : Fin n) :
    (CartesianBurgers.forward (grid h) (topology n) (Mesh2D.PeriodicMUSCL.realSeam h 0)
      (if muscl then .vanLeer else .firstOrder) (fun _ => true) 0 quadrature dt (repeatRow u))[(cellIndex n (row, col)).val] =
      u col - (dt / ((1 : ℝ) / n)) *
        (rowFirstOrMusclTransfer muscl u col - rowFirstOrMusclTransfer muscl u ((finRotate n).symm col)) := by
  cases muscl
  · exact row_advance_from_transfers h u dt row col _ _ (rowTransfer_x h false u) (rowTransfer_y h false u)
  · exact row_advance_from_transfers h u dt row col _ _ (rowTransfer_x h true u) (rowTransfer_y h true u)

end CFDLean.Exec.FV.Contracts.Entropy.Cartesian
