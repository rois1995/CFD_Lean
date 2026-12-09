import CFDLean.Exec.FV.Contracts.EulerMinmodTraces
import CFDLean.Exec.FV.Contracts.ReconstructedUpdate

noncomputable section
namespace CFDLean.Exec.FV.Contracts

open Periodic1D
variable {n : ℕ}

abbrev eulerMinmodStep (γ dx dt : ℝ) (u : Fin n → CFDLean.Vector 3) :=
  (advancePeriodic (fun _ : Fin n => dx) 1 (eulerModel γ) (conservedComponents ℝ 3)
    (muscl Scalar.minmod) (fun i => #[i]) (rusanov (eulerModel γ) (1/2)) 0 dt u).get

/-- Each half-cell sees its own exterior face and the same internal pair of selected traces. -/
def eulerMinmodCFL (γ dx dt : ℝ) (u : Fin n → CFDLean.Vector 3) : Prop :=
  ∀ c, let t := eulerMinmodTrace γ dx u
    let speed := (eulerModel γ).speed 1
    let internal := speed (t c false) (t c true)
    dt*(speed (t (prevIdx c) true) (t c false) + internal) ≤ dx ∧
    dt*(internal + speed (t c true) (t (nextIdx c) false)) ≤ dx

theorem euler_unitFace (γ : ℝ) (l r : CFDLean.Vector 3) :
    rusanov (eulerModel γ) (1/2) 1 l r = FV1D.face (FV1D.euler 1 2 γ abs Real.sqrt max) (1/2) l r := by
  let m := FV1D.euler 1 2 γ abs Real.sqrt max
  funext k
  change (1/2 : ℝ)*(1*m.flux l k + 1*m.flux r k) -
    (|(1 : ℝ)| * m.speed l r*(1/2))*(r k-l k) = (1/2)*(m.flux l k+m.flux r k) -
    (m.speed l r*(1/2))*(r k-l k)
  simp

/-- All updated cells agree with the minmod branch used by the real FV1D driver. -/
theorem euler_minmod_step_profile (γ dx dt : ℝ) (hdx : 0 < dx) (u : Array (CFDLean.Vector 3)) :
    Array.ofFn (eulerMinmodStep γ dx dt (fun i : Fin u.size => u[i])) =
      FV1D.eulerForwardEuler (.muscl .minmod) (.uniform dx) γ Real.sqrt (eulerModel γ).testAdmissible dt u := by
  change _ = reconstructedStep _ _ _ (Array.replicate u.size dx) u
    (FV1D.eulerCell .minmod 0 _ _ u)
  unfold reconstructedStep
  apply congrArg Array.ofFn
  funext c
  rw [eulerMinmodStep, advance_reconstructed_cell _ _ _ _ _ _ _ _ _ _ (eulerOps γ)]
  have hw : widthAt (Array.replicate u.size dx) c.val = dx := by
    rw [widthAt_of_lt _ (by simp)]
    simp
  simp only [FV1D.MeshOption.toWidths, Vector.getElem_ofFn, Fin.getElem_fin, Fin.eta, euler_minmod_profile_pair γ dx hdx, hw, nextIdx_prevIdx]
  change u[c] - (dt/dx) • (rusanov _ _ _ (eulerMinmodTrace _ _ _ _ true)
    (eulerMinmodTrace _ _ _ _ false) - rusanov _ _ _ (eulerMinmodTrace _ _ _ _ true)
    (eulerMinmodTrace _ _ _ _ false)) = _
  simp only [euler_minmod_selected γ dx hdx, Bool.false_eq_true, ite_false, ite_true, euler_unitFace]
  rfl

end CFDLean.Exec.FV.Contracts
