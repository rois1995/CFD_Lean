import CFDLean.Exec.E1.ShadowScalar
import CFDLean.Exec.E1.RestartSoundness

namespace CFDLean.Exec.E1.Shadow

open CFDLean.Exec
open CFDLean.Exec.E1.Interval (Method)
open CFDLean.Exec.FV (ShuOsherTableau feTableau ssprk3Tableau runTableau)

/-- Traverse the stage output so that a failed or unused cell cannot certify a point. -/
private def checkedStage {p : Nat} (values : Array (Operand p)) :
    Except Interval.Failure (Array (Operand p)) :=
  values.mapM fun cell => cell.map Except.ok

private def shadowTableau (p : Nat) (method : Method) : ShuOsherTableau (Operand p) :=
  match method with
  | .forwardEuler => feTableau
  | .ssprk3 => ssprk3Tableau 0

def produce (p : Nat) (method : Method) (dx dt : ℚ) (center : Array ℤ) :
    Except Interval.Failure (Array ℤ) := do
  if p < 16 || p > 256 || center.isEmpty || center.size > 4096 then
    throw .resourceLimit
  let width ← constant p dx
  let time ← constant p dt
  let initial ← center.mapM (fromPoint p)
  let result ← runTableau (shadowTableau p method) (T := Unit) (fun _ _ _ => ())
    (fun _ _ _ old => checkedStage (Method.sharedStep .forwardEuler (.ok width) (.ok time) old))
    (fun _ a left b right => checkedStage (axpby a left b right))
    () () (initial.map Except.ok)
  result.mapM fun cell => cell.map Point.index

end CFDLean.Exec.E1.Shadow
