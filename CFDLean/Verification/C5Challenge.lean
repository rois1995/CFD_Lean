import CFDLean.Entropy.Scalar.Burgers
import CFDLean.Exec.WenoRefinement

/-! Trusted C5 statements use the pre-existing Rusanov balance and execution profile. -/

namespace CFDLean.Verification.C5Challenge

open CFDLean.Burgers CFDLean.Exec CFDLean.Exec.FV1D.Compatibility
open CFDLean.Scalar.FiniteVolume
open scoped BigOperators

noncomputable abbrev nextCell (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size) : ℝ :=
  (uniformBurgersFirstOrder dx dt u)[i.val]'(by simp)

noncomputable abbrev eta (a : ℝ) : ℝ := a * a / 2

noncomputable abbrev faceEntropy (u : Array ℝ) (i : Fin u.size) : ℝ :=
  entropyFlux (arrayGrid u.size) entropyVariable entropyPotential Rusanov.numericalFlux
    (fun j => u[j]) i

noncomputable abbrev firstOrderCfl (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size) : Prop :=
  dt / dx * (Rusanov.waveSpeed u[prevIdx i] u[i] + Rusanov.waveSpeed u[i] u[nextIdx i]) ≤ 1 / 3

def FirstOrderCellEntropy : Prop :=
  ∀ (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size), 0 < dx → 0 ≤ dt → firstOrderCfl dx dt u i →
    eta (nextCell dx dt u i) - eta u[i] +
      dt / dx * (faceEntropy u i - faceEntropy u (prevIdx i)) ≤ 0

def FirstOrderTotalEntropy : Prop :=
  ∀ (dx dt : ℝ) (u : Array ℝ), 0 < dx → 0 ≤ dt → (∀ i, firstOrderCfl dx dt u i) →
    dx * (∑ i, eta (nextCell dx dt u i)) ≤ dx * (∑ i : Fin u.size, eta u[i]) ∧
    dx * (∑ i, nextCell dx dt u i) = dx * (∑ i : Fin u.size, u[i])

end CFDLean.Verification.C5Challenge
