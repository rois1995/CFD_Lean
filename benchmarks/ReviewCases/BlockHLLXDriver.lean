import FV1DUnifiedDriver

namespace CFDLean.ReviewCases.BlockHLLXDriver

open FV1DDriver

private def physics := burgersHLLPhysics (.explicit #[0.5, 1]) 2
private def initial : Array Float := #[1, 2]

#guard match physics.radius initial with
  | .ok (rate, cell) => rate.toBits == (8 : Float).toBits && cell == 0
  | .error _ => false

#guard match planRun ⟨1, 1, .forwardEuler, .fixedSteps 1⟩ 1 physics initial with
  | .ok plan => plan.dt.any (fun dt => dt.toBits == (0.125 : Float).toBits)
  | .error _ => false

end CFDLean.ReviewCases.BlockHLLXDriver
