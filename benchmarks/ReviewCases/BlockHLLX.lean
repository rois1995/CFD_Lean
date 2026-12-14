import CFDLean.Exec.FV.Instances.BurgersHLL
import CFDLean.Exec.FV.Instances.Burgers

namespace CFDLean.ReviewCases.BlockHLLX

open CFDLean.Exec CFDLean.Exec.FV Instances.BurgersHLL

private def word (x : Float) : UInt64 := x.toBits

#guard word (transfer line 1 1 2) == word 0.5
#guard word (transfer diagonal (0.5, 0.5) 1 2) == word 0.5
#guard word (rate line 1 1 2) == word 2
#guard word (Scalar.rusanov (1 : Float) 2) == word 0.25
#guard word (transfer line (-1) 2 1) == word (-0.5)
#guard word (transfer line 1 2 2) == word 2
#guard word (transfer diagonal (1, -1) 8 3) == word 0
#guard word (rate diagonal (1, -1) 8 3) == word 0

private def forcedSignals : Array UInt64 :=
  let states : Array Float := #[2, 2, 1]
  let fluxes := Array.ofFn (n := 3) fun i =>
    fromSignals 1 states[i.val]! states[(i.val + 1) % 3]! (1, 2)
  Array.ofFn (n := 3) fun i =>
    word (states[i.val]! - (fluxes[i.val]! - fluxes[(i.val + 2) % 3]!) / 8)

#guard forcedSignals == #[word 1.875, word 2.0625, word 1.0625]

end CFDLean.ReviewCases.BlockHLLX
