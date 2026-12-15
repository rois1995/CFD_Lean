import CFDLean.Exec.E1.DyadicRelation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Cast.Lemmas

/-! A rational basis must have a checked inverse before it can move an enclosure. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open CFDLean.Exec.E1.Interval
open scoped Matrix

structure Basis (n : Nat) where
  forward : Matrix (Fin n) (Fin n) ℚ
  inverse : Matrix (Fin n) (Fin n) ℚ

def Basis.valid {n : Nat} (basis : Basis n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    (basis.inverse * basis.forward) i j == (1 : Matrix (Fin n) (Fin n) ℚ) i j

def linearBox {p n : Nat} (matrix : Matrix (Fin n) (Fin n) ℚ) (state : Fin n → Eval p) :
    Fin n → Eval p :=
  fun i => (List.ofFn fun j => intervalCoefficient p (matrix i j) * state j).foldr (· + ·) 0
where
  intervalCoefficient (precision : Nat) (q : ℚ) : Eval precision := ⟨round precision q q⟩

private theorem linearBox_sound {p n : Nat} (matrix : Matrix (Fin n) (Fin n) ℚ)
    {state : Fin n → Eval p} {reference : Fin n → ℝ} (held : ∀ i, (state i).Fits (reference i)) :
    ∀ i, (linearBox matrix state i).Fits ((matrix.map (Rat.castHom ℝ) *ᵥ reference) i) := by
  intro i
  have fit (indices : List (Fin n)) :
      ((indices.map fun j => linearBox.intervalCoefficient p (matrix i j) * state j).foldr (· + ·) 0).Fits
        (indices.map fun j => (matrix i j : ℝ) * reference j).sum := by
    induction indices with
    | nil =>
      change (linearBox.intervalCoefficient p 0).Fits (0 : ℝ)
      simpa only [linearBox.intervalCoefficient, Rat.cast_zero] using Eval.fitsConstant p 0
    | cons j rest ih =>
      exact Eval.fitsAdd (Eval.fitsMul (Eval.fitsConstant p (matrix i j)) (held j)) ih
  have fitted := fit (List.finRange n)
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, List.sum_ofFn] at fitted
  exact fitted

def changeBoxBasis {p n : Nat} (basis : Basis n) (old : Fin n → Eval p) :
    Except String ((Fin n → Eval p) × (Fin n → Eval p)) := do
  unless basis.valid do throw "invalid-basis"
  let transformed := linearBox basis.forward old
  let reconstructed := linearBox basis.inverse transformed
  return (transformed, reconstructed)

theorem changeBoxBasis_sound {p n : Nat} {basis : Basis n} {old forward inverse : Fin n → Eval p}
    {reference : Fin n → ℝ} (held : ∀ i, (old i).Fits (reference i))
    (accepted : changeBoxBasis basis old = .ok (forward, inverse)) :
    (∀ i, (forward i).Fits ((basis.forward.map (Rat.castHom ℝ) *ᵥ reference) i)) ∧
    ∀ i, (inverse i).Fits (reference i) := by
  by_cases valid : basis.valid = true
  · have entry : ∀ i j, (basis.inverse * basis.forward) i j = (1 : Matrix (Fin n) (Fin n) ℚ) i j :=
      by simpa [Basis.valid, List.all_eq_true] using valid
    have identity : basis.inverse * basis.forward = 1 := Matrix.ext entry
    simp [changeBoxBasis, valid, pure, Except.pure] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    have mapped : basis.inverse.map (Rat.castHom ℝ) * basis.forward.map (Rat.castHom ℝ) = 1 := by
      rw [← Matrix.map_mul (f := Rat.castHom ℝ), identity]
      simp
    have direct := linearBox_sound basis.forward held
    have back := linearBox_sound basis.inverse direct
    exact ⟨direct, by simpa only [Matrix.mulVec_mulVec, mapped, Matrix.one_mulVec] using back⟩
  · simp [changeBoxBasis, valid, bind, Except.bind, throw] at accepted

end CFDLean.Exec.FV.Contracts.LongHorizon
