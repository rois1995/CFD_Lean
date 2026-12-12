import CFDLean.Verification.BurgersE0SharedVerify
import CFDLean.Exec.FV1DRefinement

/-! Reproduce each original uniform-array obligation from the shared proof on a
checkout containing both interfaces. Read the original type from the signed
declaration so the crosswalk checks its exact premises and conclusion. -/

namespace CFDLean.Verification.UniformArrayArchiveCrosswalk

open CFDLean.Exec CFDLean.Exec.FV.Contracts

theorem dispatch : type_of% @_root_.CFDLean.Exec.FV1D.burgersStep_dispatch := by
  intro α _ _ _ reconstruction integrator mesh dt u
  cases reconstruction <;> cases integrator <;> cases mesh <;>
    exact FV1D.burgersStep_shared_dispatch _ _ _ dt u

theorem fv1d_refines : type_of% @_root_.CFDLean.Exec.FV1D.burgers_refines := by
  intro n _ dx dt hdx hdt u old hu
  exact ⟨FV1D.burgers_stepArray_refines dx dt hdx hdt u old hu,
    FV1D.burgers_stepArray_eq_shared dx dt old⟩

theorem fe_size : type_of% @_root_.CFDLean.Exec.eulerStepArray_size :=
  uniformBurgersSchedule_size .forwardEuler

theorem ssprk3_size : type_of% @_root_.CFDLean.Exec.ssprk3StepArray_size :=
  uniformBurgersSchedule_size .ssprk3

theorem fe_refines : type_of% @_root_.CFDLean.Exec.eulerStepArray_refines := by
  intro n _ dx dt a u h
  exact uniformBurgersSchedule_refines .forwardEuler dx dt n a u h

theorem ssprk2_refines : type_of% @_root_.CFDLean.Exec.ssprk2StepArray_refines := by
  intro n _ dx dt a u h
  exact uniformBurgersSchedule_refines .ssprk2 dx dt n a u h

theorem ssprk3_refines : type_of% @_root_.CFDLean.Exec.ssprk3StepArray_refines := by
  intro n _ dx dt a u h
  exact uniformBurgersSchedule_refines .ssprk3 dx dt n a u h

theorem fe_refined_by : type_of% @_root_.CFDLean.Exec.eulerStepArray_refinedBy :=
  uniformBurgersSchedule_refines .forwardEuler

theorem ssprk3_refined_by : type_of% @_root_.CFDLean.Exec.ssprk3StepArray_refinedBy :=
  uniformBurgersSchedule_refines .ssprk3

theorem fe_bounds : type_of% @_root_.CFDLean.Exec.run_eulerStepArray_bounds := by
  intro dx dt m M hdx hdt hcfl a hb k
  exact (run_uniformBurgersSchedule_stable .forwardEuler dx dt m M hdx hdt hcfl a hb k).1

theorem ssprk3_bounds : type_of% @_root_.CFDLean.Exec.run_ssprk3StepArray_bounds := by
  intro dx dt m M hdx hdt hcfl a hb k
  exact (run_uniformBurgersSchedule_stable .ssprk3 dx dt m M hdx hdt hcfl a hb k).1

theorem fe_sum : type_of% @_root_.CFDLean.Exec.run_eulerStepArray_sum :=
  run_uniformBurgersSchedule_sum .forwardEuler

theorem ssprk3_sum : type_of% @_root_.CFDLean.Exec.run_ssprk3StepArray_sum :=
  run_uniformBurgersSchedule_sum .ssprk3

theorem fe_total_variation : type_of% @_root_.CFDLean.Exec.run_eulerStepArray_totalVariation_le := by
  intro dx dt m M hdx hdt hcfl a hb k
  exact (run_uniformBurgersSchedule_stable .forwardEuler dx dt m M hdx hdt hcfl a hb k).2

theorem ssprk3_total_variation : type_of% @_root_.CFDLean.Exec.run_ssprk3StepArray_totalVariation_le := by
  intro dx dt m M hdx hdt hcfl a hb k
  exact (run_uniformBurgersSchedule_stable .ssprk3 dx dt m M hdx hdt hcfl a hb k).2

theorem e0_fe_step :
    BurgersE0SharedChallenge.EulerStepRefines = BurgersE0Challenge.EulerStepRefines := rfl

theorem e0_ssprk3_step :
    BurgersE0SharedChallenge.SSPRK3StepRefines = BurgersE0Challenge.SSPRK3StepRefines := rfl

theorem e0_ssprk3_run :
    BurgersE0SharedChallenge.SSPRK3RunRefines = BurgersE0Challenge.SSPRK3RunRefines := rfl

theorem e0_ssprk3_bounds :
    BurgersE0SharedChallenge.SSPRK3RunBounds = BurgersE0Challenge.SSPRK3RunBounds := rfl

theorem e0_ssprk3_sum :
    BurgersE0SharedChallenge.SSPRK3RunSum = BurgersE0Challenge.SSPRK3RunSum := rfl

theorem e0_ssprk3_total_variation :
    BurgersE0SharedChallenge.SSPRK3RunTotalVariation =
      BurgersE0Challenge.SSPRK3RunTotalVariation := rfl

end CFDLean.Verification.UniformArrayArchiveCrosswalk
