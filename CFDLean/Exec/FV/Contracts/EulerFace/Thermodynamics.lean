import CFDLean.Physics.Euler.Thermodynamics
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerLineEntropy

/-! The native component order agrees with the physical ideal-gas variables. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.EulerFace

open CFDLean.Exec.FV1D Multidimensional
open Mesh2D.Euler (State)

def lineState (u : EulerState ℝ) : Conservative 1 := ⟨u 0, fun _ => u 1, u 2⟩

def planarState (u : State ℝ) : Conservative 2 := ⟨u 0, fun i => u i.succ.castSucc, u 3⟩

theorem lineState_pressure (γ : ℝ) (u : EulerState ℝ) :
    (lineState u).pressure γ = pressure 1 2 γ u := by
  simp only [lineState, Conservative.pressure, squareSum, Fin.sum_univ_one, pressure, pow_two]

theorem planarState_pressure (γ : ℝ) (u : State ℝ) :
    (planarState u).pressure γ = Mesh2D.Euler.pressure γ u := by
  simp only [planarState, Conservative.pressure, squareSum, Fin.sum_univ_two, pow_two]
  rfl

theorem nativeThermodynamics_agree (γ : ℝ) (u : EulerState ℝ) (v : State ℝ) :
    ((lineState u).toPrimitive γ).entropyDensity γ = eulerLineEntropy γ u ∧
    ((planarState v).toPrimitive γ).entropyDensity γ = physicalEulerEntropy γ v := by
  change -(u 0) * (Real.log ((lineState u).pressure γ) - γ * Real.log (u 0)) =
    eulerLineEntropy γ u ∧ -(v 0) * (Real.log ((planarState v).pressure γ) - γ * Real.log (v 0)) =
      physicalEulerEntropy γ v
  rw [lineState_pressure, planarState_pressure]
  exact ⟨rfl, rfl⟩

theorem normalProjection_pressure (γ : ℝ) (u : State ℝ) (n : Vector 2)
    (hn : squareSum n = 1) : ((planarState u).normalProjection n).pressure γ =
      Mesh2D.Euler.pressure γ u := by
  rw [Conservative.normalProjection_pressure γ _ n hn, planarState_pressure]

theorem lineState_admissible (γ : ℝ) (u : EulerState ℝ) :
    (lineState u).Admissible γ ↔ u ∈ eulerLineDomain γ := by
  rw [Conservative.Admissible, lineState_pressure]
  rfl

theorem planarState_admissible (γ : ℝ) (u : State ℝ) :
    (planarState u).Admissible γ ↔ u ∈ Blocks.euler2DDomain γ := by
  rw [Conservative.Admissible, planarState_pressure]
  rfl

end CFDLean.Exec.FV.Contracts.EulerFace
