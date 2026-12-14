import FV1DUnifiedDriver

namespace CFDLean.ReviewCases.BlockHLLXDriver

open FV1DDriver Exec.FV.Instances.BurgersHLL

private def physics := burgersHLLPhysics (.explicit #[0.5, 1]) 2
private def initial : Array Float := #[1, 2]

#guard match physics.radius initial with
  | .ok (rate, cell) => rate.toBits == (8 : Float).toBits && cell == 0
  | .error _ => false

#guard match planRun ⟨1, 1, .forwardEuler, .fixedSteps 1⟩ 1 physics initial with
  | .ok plan => plan.dt.any (fun dt => dt.toBits == (0.125 : Float).toBits)
  | .error _ => false

#guard (checkedHLLRate (line (α := Float)) 1 1e308 (-1e308)).isNone

end CFDLean.ReviewCases.BlockHLLXDriver
