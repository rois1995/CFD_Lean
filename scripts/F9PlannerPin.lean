import FV1DUnifiedDriver

namespace FV1DDriver

private def archivedStepCount (ratio : Float) : Except String Nat := do
  if !ratio.isFinite then throw "fixed timestep count must be finite"
  let bits := (max 1 ratio.ceil).toBits.toNat
  let significand := bits % 2^52 + 2^52
  let exponent := bits / 2^52 % 2048
  return if exponent >= 1075 then significand * 2^(exponent - 1075)
    else significand / 2^(1075 - exponent)

private def archivedStepCapMessage : String := s!"the run needs more than {maxSteps} time steps (step limit)"

def archivedPlanFromRate (options : NumericalOptions) (h speed : Float) : Except String Plan := do
  let limit := options.cfl * h
  if !limit.isFinite || limit <= 0 then throw "CFL times minimum width must be finite and positive"
  let initialDt := limit / speed
  match options.schedule with
  | .adaptive _ => return ⟨none, none⟩
  | .fixedSteps n =>
    if speed == 0 then throw "zero initial speed requires --final-time"
    if !initialDt.isFinite || initialDt <= 0 then throw "fixed timestep must be finite and positive"
    if n > maxSteps then throw archivedStepCapMessage
    return ⟨some n, some initialDt⟩
  | .fixedTime target =>
    if speed == 0 then return ⟨some 1, some target⟩
    if !initialDt.isFinite || initialDt <= 0 then throw "fixed timestep must be finite and positive"
    let n ← archivedStepCount (target / initialDt)
    if n > maxSteps then throw archivedStepCapMessage
    return ⟨some n, some (target / n.toFloat)⟩

theorem planFromRate_eq_archived (options : NumericalOptions) (h speed : Float) :
    planFromRate options h speed = archivedPlanFromRate options h speed := rfl

end FV1DDriver
