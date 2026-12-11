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
