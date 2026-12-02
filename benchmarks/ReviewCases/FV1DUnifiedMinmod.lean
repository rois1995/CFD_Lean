import CFDLean.Exec.UnifiedMUSCL

/-! Replay the width-alignment amendment through the production MUSCL kernel. -/

namespace ReviewCases.FV1DUnifiedMinmod

open CFDLean.Exec CFDLean.Exec.FV1D

local instance : Scalar Int where
  zero := 1
  abs x := max x (-x)
  max := max
  two := 2
  half := 1 / 2
  third := 1 / 3
  twoThirds := 2 / 3
  quarter := 1 / 4
  threeQuarters := 3 / 4

local instance : ScalarSign Int where
  isPos x := decide (0 < x)

private def states : Array (EulerState Int) :=
  #[triple 1 0 0, triple 5 0 0, triple 9 0 0]

private def acceptAll : EulerState Int → Bool := fun _ => true

private def slopePair (widths : Array Int) (i : Fin states.size) :=
  eulerMusclCell .minmod acceptAll widths states i

private def acceptedPair (widths : Array Int) (i : Fin states.size) :=
  eulerCell .minmod (1 : Int) acceptAll widths states i

private def owner : Fin states.size := ⟨1, by decide⟩

#guard (slopePair #[1] owner).1 0 == 3
#guard (acceptedPair #[1] owner).1 0 == 5

private def entries (pair : EulerState Int × EulerState Int) : List Int × List Int :=
  (List.ofFn pair.1, List.ofFn pair.2)

#guard (List.ofFn fun i : Fin states.size =>
  entries (slopePair #[1, 1, 1] i) == entries (acceptedPair #[1, 1, 1] i)).all id

end ReviewCases.FV1DUnifiedMinmod
