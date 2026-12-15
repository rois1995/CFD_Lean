import CFDLean.Discrete.Periodic.GradedWeno
import CFDLean.Exec.FV.Contracts.Entropy.CartesianCheck
import CFDLean.Exec.FV.Contracts.Multidimensional.WenoRelation

/-! Exact reduction of Cartesian CWENO when every periodic row has the same cell means. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Entropy.Cartesian

open CartesianWeno
open CFDLean.PeriodicMesh2D (cellIndex faceIndex neighbor)
open Mesh2D (Values)
open scoped BigOperators

variable {n : ℕ}

def repeatRow (u : Fin n → ℝ) : Values ℝ (n * n) :=
  Vector.ofFn fun i => u ((cellIndex n).symm i).2

theorem evaluate_constant (mean x : ℝ) :
    evaluate mean (Vector.replicate 4 0) x = mean := by
  simp [evaluate]

private theorem ofFn_scalar {α : Type} {d : Nat} (f : Fin d → α) (k : Fin d) : (Vector.ofFn f).get k = f k := by
  change (Vector.ofFn f)[k.val] = f k
  rw [Vector.getElem_ofFn]

def rowNormal (epsilon : {a : ℝ // 0 < a}) (u : Fin n → ℝ)
    (prev next : Fin n → Fin n) (i : Fin n) : ℝ :=
  let v := GradedWeno.gather prev next u i
  FV1D.Reconstruction.Weno.edge epsilon v.farLeft v.left v.center v.right v.farRight

private theorem normal_x (h : 2 ≤ n) (epsilon : {a : ℝ // 0 < a}) (u : Fin n → ℝ)
    (row column : Fin n) :
    (normalTraces (grid h) (scalarComponents ℝ) epsilon.val (repeatRow u))[(faceIndex n (0, row, column)).val] =
      (rowNormal epsilon u prevIdx nextIdx column,
        rowNormal epsilon u nextIdx prevIdx (finRotate n column)) := by
  simp [normalTraces, repeatRow, grid, Mesh2D.PeriodicMUSCL.realMesh, Mesh2D.Periodic.generate,
    shiftCell, neighbor, GradedWeno.gather, scalarComponents, ofFn_scalar, rowNormal,
    FV1D.Reconstruction.edge_uniform epsilon (show (0 : ℝ) < 1 by norm_num)]

private theorem normal_y (h : 2 ≤ n) (epsilon : {a : ℝ // 0 < a}) (u : Fin n → ℝ)
    (row column : Fin n) :
    (normalTraces (grid h) (scalarComponents ℝ) epsilon.val (repeatRow u))[(faceIndex n (1, row, column)).val] =
      (u column, u column) := by
  simp [normalTraces, repeatRow, grid, Mesh2D.PeriodicMUSCL.realMesh, Mesh2D.Periodic.generate,
    shiftCell, neighbor, GradedWeno.gather, scalarComponents, ofFn_scalar,
    FV1D.Reconstruction.edge_constant epsilon.property ⟨1, 1, 1, 1, 1⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

private theorem scalar_side_sample (epsilon : ℝ) (rule : Quadrature ℝ)
    (u : Fin (2 * (n * n)) → ℝ) (f : Fin (2 * (n * n))) (mean : ℝ) (q : Fin 3) :
    (sideSamples (n := n) (scalarComponents ℝ) (fun _ => true) epsilon rule u f mean)[q.val] =
      evaluate (u f) (transverse epsilon
        (GradedWeno.gather (shiftFace prevIdx) (shiftFace nextIdx) u f)) rule[q].1 := by
  have valid : (sideCandidates (n := n) (scalarComponents ℝ) epsilon rule u f).toArray.all (fun _ => true) = true :=
    Array.all_eq_true'.2 (fun _ _ => rfl)
  unfold sideSamples
  rw [ite_eq_left valid]
  simp only [sideCandidates, Vector.getElem_map, ofFn_scalar, scalarComponents, Fin.getElem_fin]
  rfl

private theorem shift_x_face (step : Fin n → Fin n) (row col : Fin n) :
    shiftFace step (faceIndex n (0, row, col)) = faceIndex n (0, step row, col) := by
  simp [shiftFace, shiftCell]

private theorem shift_y_face (step : Fin n → Fin n) (row col : Fin n) :
    shiftFace step (faceIndex n (1, row, col)) = faceIndex n (1, row, step col) := by
  simp [shiftFace, shiftCell]

/-- Every point on an x-face has the original uniform one-dimensional WENO endpoints. -/
theorem weno_repeatRow_x (h : 2 ≤ n) (epsilon : {a : ℝ // 0 < a}) (u : Fin n → ℝ)
    (row column : Fin n) (q : Fin 3) :
    let samples := faceSamples (grid h) (scalarComponents ℝ) (fun _ => true) epsilon.val quadrature (repeatRow u)
    let pair := samples[faceIndex n (0, row, column)]
    (pair.1[q], pair.2[q]) =
      (rowNormal epsilon u prevIdx nextIdx column, rowNormal epsilon u nextIdx prevIdx (finRotate n column)) := by
  simp only [faceSamples, Fin.getElem_fin, Vector.getElem_ofFn, scalar_side_sample, GradedWeno.gather, Fin.eta, shift_x_face, normal_x h epsilon u,
    Multidimensional.transverse_constant, evaluate_constant]

/-- On y-faces the two reconstructed traces coincide and are independent of the row. -/
theorem weno_repeatRow_y (h : 2 ≤ n) (epsilon : {a : ℝ // 0 < a}) (u : Fin n → ℝ)
    (row column : Fin n) (q : Fin 3) :
    let samples := faceSamples (grid h) (scalarComponents ℝ) (fun _ => true) epsilon.val quadrature (repeatRow u)
    let pair := samples[faceIndex n (1, row, column)]
    let value := evaluate (u column) (transverse epsilon.val (GradedWeno.gather prevIdx nextIdx u column))
      quadrature[q].1
    (pair.1[q], pair.2[q]) = (value, value) := by
  simp only [faceSamples, Fin.getElem_fin, Vector.getElem_ofFn, scalar_side_sample, GradedWeno.gather, Fin.eta, shift_y_face, normal_y h epsilon u]

end CFDLean.Exec.FV.Contracts.Entropy.Cartesian
