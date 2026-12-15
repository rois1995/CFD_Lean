import CFDLean.Entropy.Scalar.FullyDiscrete
import CFDLean.Exec.WenoRefinement

/-! Binding of the discrete scalar entropy balance to the shared periodic array profile. -/

namespace CFDLean.Exec.FV.Contracts.Entropy

open CFDLean.Scalar.FiniteVolume
open FV1D.Compatibility
open scoped BigOperators

noncomputable def firstOrderCell (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size) : ℝ :=
  (uniformBurgersFirstOrder dx dt u)[i.val]'(by simp)

theorem firstOrderCell_eq (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size) :
    firstOrderCell dx dt u i = burgersEntropyStep (arrayGrid u.size) dx dt (fun j => u[j]) i := by
  rw [firstOrderCell, uniformBurgersFirstOrder_apply]
  simp only [burgersEntropyStep, Time.ForwardEuler.step, rhs, interfaceFlux,
    Burgers.Rusanov.numericalFlux, rusanov_eq, Periodic.Grid.next_prev]
  rfl

theorem firstOrder_cell_entropy (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size)
    (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hcfl : burgersEntropyCfl (arrayGrid u.size) dx dt (fun j => u[j]) i) :
    quadraticEntropy (firstOrderCell dx dt u i) - quadraticEntropy u[i] +
      (dt / dx) * (burgersEntropyFlux (arrayGrid u.size) (fun j => u[j]) i -
        burgersEntropyFlux (arrayGrid u.size) (fun j => u[j]) ((arrayGrid u.size).prev i)) ≤ 0 := by
  rw [firstOrderCell_eq]
  exact burgersEntropyStep_cell (arrayGrid u.size) dx dt (fun j => u[j]) i hdx hdt hcfl

theorem firstOrder_total_entropy (dx dt : ℝ) (u : Array ℝ)
    (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hcfl : ∀ i, burgersEntropyCfl (arrayGrid u.size) dx dt (fun j => u[j]) i) :
    dx * (∑ i, quadraticEntropy (firstOrderCell dx dt u i)) ≤
      dx * (∑ i : Fin u.size, quadraticEntropy u[i]) ∧
    dx * (∑ i, firstOrderCell dx dt u i) = dx * (∑ i : Fin u.size, u[i]) := by
  simp only [firstOrderCell_eq]
  exact ⟨burgersEntropyStep_total (arrayGrid u.size) dx dt (fun j => u[j]) hdx hdt hcfl,
    burgersEntropyStep_mass (arrayGrid u.size) dx dt (fun j => u[j]) hdx.ne'⟩

end CFDLean.Exec.FV.Contracts.Entropy
