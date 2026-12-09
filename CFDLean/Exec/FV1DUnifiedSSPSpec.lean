import CFDLean.Exec.FV1DUnifiedSSP
import CFDLean.Exec.UnifiedMUSCLSpec

/-! The exact-real Euler SSP targets and their frozen input conditions. -/

noncomputable section
namespace CFDLean.Exec.FV1D

open Periodic

/-- Only WENO needs a positive regularization parameter. -/
def ReconstructionOption.Regularized : ReconstructionOption ℝ → Prop
  | .wenoJS5 ε => 0 < ε
  | _ => True

/-- The selected mesh stores one strictly positive width per cell. -/
def MeshOption.WellFormed (mesh : MeshOption ℝ) (n : Nat) : Prop :=
  let w := mesh.toWidths n
  w.size = n ∧ ∀ i : Fin w.size, 0 < w[i]

/-- The exact-real Euler FE operator from the frozen routes. -/
def realEulerForwardEuler {I : Type} (r : ReconstructionOption ℝ) (hε : r.Regularized)
    (m : Mesh1D I) (γ dt : ℝ) : (I → EulerState ℝ) → I → EulerState ℝ :=
  let H := CFDLean.FV1D.face (Euler1D.flux γ) (Euler1D.speed γ)
  match r with
  | .firstOrder => CFDLean.FV1D.Nonuniform.firstOrderStep m H dt
  | .muscl .minmod => (realEulerReconstruction .minmod m ⟨1, zero_lt_one⟩ γ).step H dt
  | .muscl L => (realEulerMusclReconstruction L m γ).step H dt
  | .wenoJS5 ε => (realEulerReconstruction .weno m ⟨ε, hε⟩ γ).step H dt

/-- Strict Euler admissibility of every cell in a stored field. -/
def EulerFieldAdmissible (γ : ℝ) (u : Array (EulerState ℝ)) : Prop :=
  ∀ i : Fin u.size, (Euler1D.decode u[i]).Admissible γ

end CFDLean.Exec.FV1D
