import CFDLean.Exec.FV.Contracts.LongHorizon.Segments

/-! Small continuation controls for the F6 segment fold. -/

namespace CFDLean.Verification.FVLongHorizon

open Lean CFDLean.Exec.FV.Contracts.Multidimensional CFDLean.Exec.FV.Contracts.LongHorizon

private def observation (expected : Nat) : ObservedStep :=
  ⟨1, Vector.ofFn (fun _ => Array.replicate expected 0), #v[.null, .null, .null]⟩

private def advance (state : Nat) (obs : ObservedStep) : Except Refusal (TrajectoryStep Nat) :=
  if obs.slots[0].size == state then .ok ⟨(state + 1 : Nat), state + 1, #[]⟩
  else .error (.interval .invalidParameters)

example : Option.map (fun r => (r.enclosure, r.reports.map Prod.fst))
    (certifySegments advance 0 [[observation 0, observation 1], [observation 2]]).toOption =
    some (3, [1, 2, 3]) := by
  decide

example : (certifySegments advance 0 [[observation 2], [observation 0, observation 1]]).toOption.isNone :=
  by decide

example : (certifySegments advance 0 [[observation 2]]).toOption.isNone := by decide

end CFDLean.Verification.FVLongHorizon
