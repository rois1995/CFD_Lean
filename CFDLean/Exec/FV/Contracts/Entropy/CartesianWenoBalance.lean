import CFDLean.Exec.FV.Contracts.Entropy.CartesianWenoRows

/-! Reduction of the conservative Cartesian WENO advance on repeated rows. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Entropy.Cartesian

open CFDLean.PeriodicMesh2D (Cell Face cellIndex faceIndex neighbor)
open CFDLean.Scalar.FiniteVolume.ClosedMesh (candidate divergence)
open Mesh2D (Area Values)
open scoped BigOperators

variable {n : ℕ}

theorem ownerOf (h : 2 ≤ n) (d : Fin 2) (c : Cell n) :
    (geometry h).interfaces.tail (faceIndex n (d, c)) = cellIndex n c := by
  simp [Mesh2D.geometry, grid, Mesh2D.PeriodicMUSCL.realMesh, Mesh2D.Periodic.generate]

theorem neighborOf (h : 2 ≤ n) (d : Fin 2) (c : Cell n) :
    (geometry h).interfaces.head (faceIndex n (d, c)) = cellIndex n (neighbor d c) := by
  simp [Mesh2D.geometry, grid, Mesh2D.PeriodicMUSCL.realMesh, Mesh2D.Periodic.generate]

theorem areaOf (h : 2 ≤ n) (d : Fin 2) (c : Cell n) :
    (grid h).interior[(faceIndex n (d, c)).val].area =
      if d = 0 then ((1 : ℝ) / n, 0) else (0, (1 : ℝ) / n) := by
  simp [grid, Mesh2D.PeriodicMUSCL.realMesh, Mesh2D.Periodic.generate]

private theorem divergence_directions (h : 2 ≤ n) (transfer : Values ℝ (2 * (n * n))) (c : Cell n) :
    divergence (geometry h).interfaces transfer.get (cellIndex n c) =
      ∑ d : Fin 2, (transfer[faceIndex n (d, c)] - transfer[faceIndex n (d, (neighbor d).symm c)]) := by
  simp only [divergence, FixedMesh.residual, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  let term (j : Fin (2 * (n * n))) :=
    FixedMesh.interior (geometry h).interfaces j (transfer.get j) (cellIndex n c)
  change (∑ j, term j) = _
  rw [← Fintype.sum_equiv (faceIndex n) (fun f => term (faceIndex n f)) term (fun _ => rfl),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  simp [term, FixedMesh.interior, ownerOf, neighborOf, Finset.sum_sub_distrib,
    ← (neighbor d).eq_symm_apply, Finset.sum_ite_eq']
  rfl

private theorem integrate_constant (area : Area ℝ) (l r : ℝ) :
    CartesianWeno.integrate Periodic2D.burgersModel Periodic2D.burgersTransfer quadrature area
      (Vector.replicate 3 l) (Vector.replicate 3 r) = Periodic2D.burgersTransfer area l r := by
  simp only [CartesianWeno.integrate, Fin.foldl_succ, Fin.foldl_zero, Fin.getElem_fin, Vector.getElem_replicate]
  change 0 + (5 / 18 : ℝ) * _ + (4 / 9 : ℝ) * _ + (5 / 18 : ℝ) * _ = _
  ring

private def rowSamples (h : 2 ≤ n) (epsilon : {a : ℝ // 0 < a}) (u : Fin n → ℝ) :=
  CartesianWeno.faceSamples (grid h) (scalarComponents ℝ) (fun _ => true) epsilon.val quadrature (repeatRow u)

private def rowTransfers (h : 2 ≤ n) (epsilon : {a : ℝ // 0 < a}) (u : Fin n → ℝ) :=
  CartesianWeno.integratedTransfers (grid h) Periodic2D.burgersModel Periodic2D.burgersTransfer quadrature
    (rowSamples h epsilon u)

private def lineTransfer (epsilon : {a : ℝ // 0 < a}) (u : Fin n → ℝ) (col : Fin n) : ℝ :=
  Burgers.Rusanov.eval (rowNormal epsilon u prevIdx nextIdx col)
    (rowNormal epsilon u nextIdx prevIdx (finRotate n col))

private theorem transfers_x (h : 2 ≤ n) (epsilon : {a : ℝ // 0 < a}) (u : Fin n → ℝ) (row col : Fin n) :
    (rowTransfers h epsilon u)[(faceIndex n (0, row, col)).val] = (1 : ℝ) / n * lineTransfer epsilon u col := by
  let l := rowNormal epsilon u prevIdx nextIdx col
  let r := rowNormal epsilon u nextIdx prevIdx (finRotate n col)
  have samples : (rowSamples h epsilon u)[(faceIndex n (0, row, col)).val] =
      (Vector.replicate 3 l, Vector.replicate 3 r) := by
    apply Prod.ext <;> apply Vector.ext <;> intro j hj
    · simpa only [Vector.getElem_replicate, Fin.getElem_fin, rowSamples, l] using
        congrArg Prod.fst (weno_repeatRow_x h epsilon u row col ⟨j, hj⟩)
    · simpa only [Vector.getElem_replicate, Fin.getElem_fin, rowSamples, r] using
        congrArg Prod.snd (weno_repeatRow_x h epsilon u row col ⟨j, hj⟩)
  simp only [rowTransfers, CartesianWeno.integratedTransfers, Vector.getElem_ofFn, Fin.getElem_fin,
    samples, integrate_constant, areaOf]
  simp only [ite_true, Periodic2D.burgersTransfer, Instances.burgersDiagonalTransfer_apply]
  have hq : (0 : ℝ) ≤ (1 : ℝ) / n := by positivity
  change (((1 : ℝ) / n + 0) * ((l * l / 2 + r * r / 2) / 2) -
    (abs ((1 : ℝ) / n + 0) * max (abs l) (abs r) / 2) * (r - l)) =
    (1 : ℝ) / n * Burgers.Rusanov.eval l r
  rw [add_zero, abs_of_nonneg hq]
  simp only [Burgers.Rusanov.eval, Burgers.Rusanov.waveSpeed, Burgers.physicalFlux]
  ring

private theorem transfers_y (h : 2 ≤ n) (epsilon : {a : ℝ // 0 < a}) (u : Fin n → ℝ) (row other col : Fin n) :
    (rowTransfers h epsilon u)[(faceIndex n (1, row, col)).val] =
      (rowTransfers h epsilon u)[(faceIndex n (1, other, col)).val] := by
  have samples : (rowSamples h epsilon u)[(faceIndex n (1, row, col)).val] =
      (rowSamples h epsilon u)[(faceIndex n (1, other, col)).val] := by
    apply Prod.ext <;> apply Vector.ext <;> intro j hj
    · simpa only [Fin.getElem_fin, rowSamples] using congrArg Prod.fst
        ((weno_repeatRow_y h epsilon u row col ⟨j, hj⟩).trans
          (weno_repeatRow_y h epsilon u other col ⟨j, hj⟩).symm)
    · simpa only [Fin.getElem_fin, rowSamples] using congrArg Prod.snd
        ((weno_repeatRow_y h epsilon u row col ⟨j, hj⟩).trans
          (weno_repeatRow_y h epsilon u other col ⟨j, hj⟩).symm)
  simp only [rowTransfers, CartesianWeno.integratedTransfers, Vector.getElem_ofFn, Fin.getElem_fin, samples, areaOf]

theorem row_advance_from_transfers (h : 2 ≤ n) (u : Fin n → ℝ)
    (dt : ℝ) (row col : Fin n) (transfer : Values ℝ (2 * (n * n))) (line : Fin n → ℝ)
    (xTransfer : ∀ a b, transfer[(faceIndex n (0, a, b)).val] = (1 : ℝ) / n * line b)
    (yTransfer : ∀ a b c, transfer[(faceIndex n (1, a, c)).val] = transfer[(faceIndex n (1, b, c)).val]) :
    (advance h dt (repeatRow u) transfer)[(cellIndex n (row, col)).val] =
      u col - (dt / ((1 : ℝ) / n)) * (line col - line ((finRotate n).symm col)) := by
  rw [← Fin.getElem_fin, advance_eq_candidate]
  simp only [candidate, FixedMesh.step, smul_eq_mul, divergence_directions, Fin.sum_univ_two, Fin.getElem_fin]
  have x : (neighbor (0 : Fin 2)).symm (row, col) = (row, (finRotate n).symm col) := by
    simp [neighbor]
  have y : (neighbor (1 : Fin 2)).symm (row, col) = ((finRotate n).symm row, col) := by
    simp [neighbor]
  simp only [x, y, xTransfer, yTransfer row ((finRotate n).symm row) col, sub_self, add_zero]
  have vol : (geometry h).volume (cellIndex n (row, col)) = ((1 : ℝ) / n) * ((1 : ℝ) / n) := by
    simp [Mesh2D.geometry, grid, Mesh2D.PeriodicMUSCL.realMesh, Mesh2D.Periodic.generate]
  have hq : (1 : ℝ) / n ≠ 0 := by positivity
  have held : (repeatRow u).get (cellIndex n (row, col)) = u col := by
    change (repeatRow u)[(cellIndex n (row, col)).val] = u col
    simp [repeatRow]
  rw [vol, held]
  field_simp [hq]

/-- On repeated rows the exact Gauss nodes drop out of the WENO update, and the y-transfers cancel. -/
theorem weno_repeatRow_advance (h : 2 ≤ n) (epsilon : {a : ℝ // 0 < a}) (u : Fin n → ℝ)
    (dt : ℝ) (row col : Fin n) :
    (CartesianBurgers.forward (grid h) (topology n) (Mesh2D.PeriodicMUSCL.realSeam h 0)
      .weno (fun _ => true) epsilon.val quadrature dt (repeatRow u))[(cellIndex n (row, col)).val] =
      u col - (dt / ((1 : ℝ) / n)) *
        (lineTransfer epsilon u col - lineTransfer epsilon u ((finRotate n).symm col)) :=
  row_advance_from_transfers h u dt row col _ _ (transfers_x h epsilon u) (transfers_y h epsilon u)

/-- A row-repeated state has the same weighted moment as its one-dimensional profile. -/
theorem repeatRow_moment (h : 2 ≤ n) (u : Fin n → ℝ) (moment : ℝ → ℝ) :
    (∑ i : Fin (n * n), (geometry h).volume i * moment ((repeatRow u).get i)) =
      ∑ i : Fin n, ((1 : ℝ) / n) * moment (u i) := by
  let term (i : Fin (n * n)) := (geometry h).volume i * moment ((repeatRow u).get i)
  change (∑ i, term i) = _
  rw [← Fintype.sum_equiv (cellIndex n) (fun c => term (cellIndex n c)) term (fun _ => rfl),
    Fintype.sum_prod_type]
  have volume (c : Cell n) : (geometry h).volume (cellIndex n c) = ((1 : ℝ) / n) * ((1 : ℝ) / n) := by
    simp [Mesh2D.geometry, grid, Mesh2D.PeriodicMUSCL.realMesh, Mesh2D.Periodic.generate]
  have read (c : Cell n) : (repeatRow u).get (cellIndex n c) = u c.2 := by
    change (repeatRow u)[(cellIndex n c).val] = u c.2
    simp [repeatRow]
  simp only [term, volume, read, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hn]

end CFDLean.Exec.FV.Contracts.Entropy.Cartesian
