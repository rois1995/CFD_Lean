import CFDLean.Exec.FV1DUnifiedSSP
import CFDLean.Verification.BurgersE0SharedChallenge
import CFDLean.Verification.BurgersE0Verify
import CFDLean.Verification.ContractsBurgersUniform

noncomputable section

namespace CFDLean.Verification.BurgersE0SharedVerify

open BurgersE0SharedChallenge
open BurgersE0Verify (eulerStep_eq represents_iff)
open CFDLean.Exec.FV.Contracts

theorem euler_step_refines : EulerStepRefines := by
  intro n _ dx dt a u h
  rw [eulerStep_eq]
  exact (represents_iff _ _).mpr (Exec.uniformBurgersFirstOrder_refines dx dt ((represents_iff _ _).mp h))

theorem ssprk3_step_refines : SSPRK3StepRefines := by
  intro n _ dx dt a u h
  rw [eulerStep_eq]
  exact (represents_iff _ _).mpr (Exec.uniformBurgersSSPRK3_refines dx dt ((represents_iff _ _).mp h))

theorem ssprk3_run_refines : SSPRK3RunRefines := by
  intro n _ dx dt a u k h
  rw [eulerStep_eq]
  exact (represents_iff _ _).mpr
    (Exec.run_refines (fun _ _ hStep => Exec.uniformBurgersSSPRK3_refines dx dt hStep)
      k ((represents_iff _ _).mp h))

theorem ssprk3_run_bounds : SSPRK3RunBounds := by
  intro dx dt m M a k hdx hdt hcfl hb
  exact (run_uniformBurgersSchedule_stable .ssprk3 dx dt m M hdx hdt hcfl a hb k).1

theorem ssprk3_run_sum : SSPRK3RunSum := by
  intro dx dt a k hdx
  exact run_uniformBurgersSchedule_sum .ssprk3 dx dt hdx a k

theorem ssprk3_run_total_variation : SSPRK3RunTotalVariation := by
  intro dx dt m M a k hdx hdt hcfl hb
  exact (run_uniformBurgersSchedule_stable .ssprk3 dx dt m M hdx hdt hcfl a hb k).2

end CFDLean.Verification.BurgersE0SharedVerify

namespace CFDLean.Exec.FV1D

open _root_.CFDLean.Exec.Scalar

variable {α : Type} [Scalar α] [ScalarSign α] [∀ n, OfNat α n]

/-- U-I. Every Burgers selector combination reduces to its specified shared path. -/
theorem burgersStep_shared_dispatch (reconstruction : ReconstructionOption α) (integrator : TimeIntegrator)
    (mesh : MeshOption α) (dt : α) (u : Array α) :
    burgersStep reconstruction integrator mesh dt u =
      match reconstruction with
      | .firstOrder =>
        match mesh, integrator with
        | .uniform dx, method => Compatibility.uniformBurgersSchedule method dx dt u
        | .explicit w, .forwardEuler => nonuniformStepArray burgers half dt w u
        | .explicit w, .ssprk2 => burgersNonuniformSsprk2 dt w u
        | .explicit w, .ssprk3 => burgersNonuniformSsprk3 dt w u
      | .muscl L =>
        match mesh, integrator with
        | .uniform dx, .forwardEuler => limiterEulerStepArray L dx dt u
        | .uniform dx, .ssprk2 => limiterSsprk2StepArray L dx dt u
        | .uniform dx, .ssprk3 => limiterSsprk3StepArray L dx dt u
        | .explicit w, .forwardEuler => nuLimiterEulerStepArray L dt w u
        | .explicit w, .ssprk2 => nuLimiterSsprk2StepArray L dt w u
        | .explicit w, .ssprk3 => nuLimiterSsprk3StepArray L dt w u
      | .wenoJS5 ε =>
        let w := mesh.toWidths u.size
        match integrator with
        | .forwardEuler => burgersWenoStep ε dt w u
        | .ssprk2 => burgersWenoSsprk2 ε dt w u
        | .ssprk3 => burgersWenoSsprk3 ε dt w u := by
  cases reconstruction <;> cases mesh <;> cases integrator <;> rfl

end CFDLean.Exec.FV1D
