import CFDLean.Exec.FV.Contracts.InvariantDomain

noncomputable section
namespace CFDLean.Exec.FV.Contracts

open Periodic1D
variable {S : Type} [AddCommGroup S] [Module ℝ S] {n : ℕ}

/-- The selected canonical first-order update on the uniform periodic line. -/
abbrev uniformStep (model : Model ℝ ℝ S) (coordinates : Components ℝ S) (dx dt : ℝ)
    (u : Fin n → S) : Fin n → S :=
  (advancePeriodic (fun _ => dx) 1 model coordinates firstOrder (fun i => #[i])
    (rusanov model (1/2)) 0 dt u).get

theorem uniformStep_refines [NeZero n] (model : Model ℝ ℝ S) (ops : RealStateOps model)
    (coordinates : Components ℝ S) (F : S → S) (speed : S → S → ℝ)
    (flux_eq : model.flux 1 = F) (speed_eq : model.speed 1 = speed)
    (dx dt : ℝ) (u : ZMod n → S) (c : Fin n)
    (roundTrip : SelectedRoundTrip model coordinates (fun i => #[i]) (fun i : Fin n => u i.val)) :
    uniformStep model coordinates dx dt (fun i : Fin n => u i.val) c =
      CFDLean.FV1D.step (Periodic.zmodGrid n) F speed dx dt u c.val := by
  rw [uniformStep, advance_firstOrder _ model ops _ _ _ _ roundTrip c]
  simp only [rusanov_eq model ops, flux_eq, speed_eq, natCast_nextIdx rfl, natCast_prevIdx rfl,
    CFDLean.FV1D.step, CFDLean.FV1D.face, Periodic.Grid.next_prev]
  simp only [div_eq_mul_inv, one_mul]

theorem uniformStep_balance (model : Model ℝ ℝ S) (ops : RealStateOps model)
    (coordinates : Components ℝ S) (dx dt : ℝ) (hdx : 0 < dx) (u : Fin n → S)
    (observe : S →ₗ[ℝ] ℝ) :
    (∑ c, dx • uniformStep model coordinates dx dt u c) = ∑ c, dx • u c ∧
    (∑ c, dx * observe (uniformStep model coordinates dx dt u c)) = ∑ c, dx * observe (u c) := by
  simp only [uniformStep, advancePeriodic_get]
  exact ⟨weightedState_advanceFV _ model ops.zero ops.add ops.sub ops.scale (fun _ => hdx) _ _ _ u,
    weightedAmount_advanceFV _ model ops.zero ops.add ops.sub ops.scale (fun _ => hdx) _ observe _ _ u⟩

end CFDLean.Exec.FV.Contracts
