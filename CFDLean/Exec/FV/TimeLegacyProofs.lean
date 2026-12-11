import CFDLean.Exec.FV.TimeCompatibility
import CFDLean.Exec.FV1DUnifiedSSP

/-! Composition equalities for legacy schedules, before choosing a common spatial FE realization. -/

namespace CFDLean.Exec.FV1D.Compatibility

variable {α X : Type} [Scalar α]

theorem ssprk2StepArray_eqTableau (dx dt : α) (u : Array α) :
    ssprk2StepArray dx dt u = runAutonomous (FV.ssprk2Tableau (@Zero.zero α Scalar.toZero)) (eulerStepArray dx dt) axpby u := rfl

theorem ssprk3StepArray_eqTableau (dx dt : α) (u : Array α) :
    ssprk3StepArray dx dt u = runAutonomous (FV.ssprk3Tableau (@Zero.zero α Scalar.toZero)) (eulerStepArray dx dt) axpby u := rfl

theorem musclSsprk2StepArray_eqTableau (dx dt : α) (u : Array α) :
    musclSsprk2StepArray dx dt u =
      runAutonomous (FV.ssprk2Tableau (@Zero.zero α Scalar.toZero)) (musclEulerStepArray dx dt) axpby u := rfl

theorem musclSsprk3StepArray_eqTableau (dx dt : α) (u : Array α) :
    musclSsprk3StepArray dx dt u =
      runAutonomous (FV.ssprk3Tableau (@Zero.zero α Scalar.toZero)) (musclEulerStepArray dx dt) axpby u := rfl

theorem burgersNonuniformSsprk2_eqTableau (dt : α) (w u : Array α) :
    burgersNonuniformSsprk2 dt w u =
      runAutonomous (FV.ssprk2Tableau (@Zero.zero α Scalar.toZero)) (nonuniformStepArray burgers Scalar.half dt w) axpby u := rfl

theorem burgersNonuniformSsprk3_eqTableau (dt : α) (w u : Array α) :
    burgersNonuniformSsprk3 dt w u =
      runAutonomous (FV.ssprk3Tableau (@Zero.zero α Scalar.toZero)) (nonuniformStepArray burgers Scalar.half dt w) axpby u := rfl

variable [ScalarSign α]

theorem limiterSsprk2StepArray_eqTableau (limiter : Limiter) (dx dt : α) (u : Array α) :
    limiterSsprk2StepArray limiter dx dt u =
      runAutonomous (FV.ssprk2Tableau (@Zero.zero α Scalar.toZero)) (limiterEulerStepArray limiter dx dt) axpby u := rfl

theorem limiterSsprk3StepArray_eqTableau (limiter : Limiter) (dx dt : α) (u : Array α) :
    limiterSsprk3StepArray limiter dx dt u =
      runAutonomous (FV.ssprk3Tableau (@Zero.zero α Scalar.toZero)) (limiterEulerStepArray limiter dx dt) axpby u := rfl

theorem nuLimiterSsprk2StepArray_eqTableau (limiter : Limiter) (dt : α) (w u : Array α) :
    nuLimiterSsprk2StepArray limiter dt w u =
      runAutonomous (FV.ssprk2Tableau (@Zero.zero α Scalar.toZero)) (nuLimiterEulerStepArray limiter dt w) axpby u := rfl

theorem nuLimiterSsprk3StepArray_eqTableau (limiter : Limiter) (dt : α) (w u : Array α) :
    nuLimiterSsprk3StepArray limiter dt w u =
      runAutonomous (FV.ssprk3Tableau (@Zero.zero α Scalar.toZero)) (nuLimiterEulerStepArray limiter dt w) axpby u := rfl

variable [∀ n, OfNat α n]

omit [ScalarSign α] in
theorem burgersWenoSsprk2_eqTableau (epsilon dt : α) (w u : Array α) :
    burgersWenoSsprk2 epsilon dt w u =
      runAutonomous (FV.ssprk2Tableau (@Zero.zero α Scalar.toZero)) (burgersWenoStep epsilon dt w) axpby u := rfl

omit [ScalarSign α] in
theorem burgersWenoSsprk3_eqTableau (epsilon dt : α) (w u : Array α) :
    burgersWenoSsprk3 epsilon dt w u =
      runAutonomous (FV.ssprk3Tableau (@Zero.zero α Scalar.toZero)) (burgersWenoStep epsilon dt w) axpby u := rfl

theorem eulerSsprk2Step_eqTableau (r : ReconstructionOption α) (mesh : MeshOption α)
    (gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α) (u : Array (EulerState α)) :
    eulerSsprk2Step r mesh gamma sqrt valid dt u =
      runAutonomous (FV.ssprk2Tableau (@Zero.zero α Scalar.toZero)) (eulerForwardEuler r mesh gamma sqrt valid dt) eulerBlend u := rfl

theorem eulerSsprk3Step_eqTableau (r : ReconstructionOption α) (mesh : MeshOption α)
    (gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α) (u : Array (EulerState α)) :
    eulerSsprk3Step r mesh gamma sqrt valid dt u =
      runAutonomous (FV.ssprk3Tableau (@Zero.zero α Scalar.toZero)) (eulerForwardEuler r mesh gamma sqrt valid dt) eulerBlend u := rfl

end CFDLean.Exec.FV1D.Compatibility
