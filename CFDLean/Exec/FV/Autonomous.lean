import CFDLean.Exec.FV.Tableau

/-! Method selection for pure autonomous finite-volume tableaus. -/

namespace CFDLean.Exec.FV1D

inductive TimeIntegrator where
  | forwardEuler
  | ssprk2
  | ssprk3

namespace Compatibility

variable {α X : Type}

def runAutonomous (tab : FV.ShuOsherTableau α) (step : X → X)
    (blend : α → X → α → X → X) (u : X) : X :=
  FV.runTableau (M := Id) tab (T := Unit) (fun _ _ _ => ())
    (fun _ _ _ => step) (fun _ => blend) () () u

variable [Scalar α]

@[simp] theorem runAutonomous_fe (step : X → X) (blend : α → X → α → X → X) (u : X) :
    runAutonomous FV.feTableau step blend u = step u := rfl

def runLegacySchedule (method : TimeIntegrator) (step : X → X)
    (blend : α → X → α → X → X) (u : X) : X :=
  runAutonomous (match method with
    | .forwardEuler => FV.feTableau (α := α)
    | .ssprk2 => FV.ssprk2Tableau (@Zero.zero α Scalar.toZero)
    | .ssprk3 => FV.ssprk3Tableau (@Zero.zero α Scalar.toZero)) step blend u

end Compatibility
end CFDLean.Exec.FV1D
