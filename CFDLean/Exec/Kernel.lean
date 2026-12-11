import CFDLean.Exec.FV.Instances.BurgersPeriodic

/-! Compatibility names for the original uniform Burgers array API. -/

namespace CFDLean.Exec

open FV1D.Compatibility

variable {α : Type} [Scalar α]

/-- The uniform periodic Rusanov Forward Euler step. -/
def eulerStepArray (dx dt : α) (u : Array α) : Array α :=
  uniformBurgersFirstOrder dx dt u

/-- The uniform Rusanov step evaluated with the SSPRK2 tableau. -/
def ssprk2StepArray (dx dt : α) (u : Array α) : Array α :=
  uniformBurgersSchedule .ssprk2 dx dt u

/-- The uniform Rusanov step evaluated with the SSPRK3 tableau. -/
def ssprk3StepArray (dx dt : α) (u : Array α) : Array α :=
  uniformBurgersSchedule .ssprk3 dx dt u

end CFDLean.Exec
