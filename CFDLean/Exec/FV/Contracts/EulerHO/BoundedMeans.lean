import CFDLean.Exec.FV.Contracts.Blocks.HO.WENO
import CFDLean.Exec.RealScalar

/-! Conservative weights for the bounded normal and transverse sample groups. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Blocks HighOrderSamples
open scoped BigOperators

/-- Grading changes the two traces but the width-aware MUSCL kernel
still adds or subtracts the same displacement of its center. -/
theorem graded_muscl_midpoint {n : Nat} (width : Fin n → ℝ) (limit : ℝ → ℝ → ℝ)
    (u : Fin n → ℝ) (cell : Fin n) :
    let trace := Internal.muscl1D (width := width) (unitArea := 1) .canonical limit u cell
    (trace (cell, false) + trace (cell, true)) / 2 = u cell := by
  simp [Internal.muscl1D]

/-- Every checked transverse polynomial uses the same zero-mean basis.
The Lobatto middle restores each line mean regardless of its two face values. -/
theorem transverse_lobatto_mean (center : ℝ) (polynomial : CartesianWeno.Polynomial ℝ)
    (left right : Fin 3 → ℝ) :
    let sample (j : Fin 3) := CartesianWeno.evaluate center polynomial (gaussLegendre3[j]).1
    (∑ j : Fin 3, (gaussLegendre3[j]).2 *
      (left j / 6 + (2 / 3) * lobattoMiddle (sample j) (left j) (right j) + right j / 6)) =
      center := by
  dsimp only
  simp only [lobatto_mean]
  exact transverse_quadrature_mean center polynomial

/-- The two affine directions each carry one half of the same cell mean. -/
theorem tensor_lobatto_mean (center : ℝ) (polynomial : Fin 2 → CartesianWeno.Polynomial ℝ)
    (left right : Fin 2 → Fin 3 → ℝ) :
    let sample (d : Fin 2) (j : Fin 3) :=
      CartesianWeno.evaluate center (polynomial d) (gaussLegendre3[j]).1
    (∑ d : Fin 2, (1/2 : ℝ) * ∑ j : Fin 3, (gaussLegendre3[j]).2 *
      (left d j / 6 + (2 / 3) * lobattoMiddle (sample d j) (left d j) (right d j) + right d j / 6)) =
      center := by
  dsimp only
  rw [Fin.sum_univ_two, transverse_lobatto_mean, transverse_lobatto_mean]
  ring

end CFDLean.Exec.FV.Contracts.EulerHO
