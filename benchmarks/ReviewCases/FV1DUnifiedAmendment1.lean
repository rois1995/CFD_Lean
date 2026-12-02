import CFDLean.Exec.EulerReconstruction

/-! Exact controls for the FV1D-U amendment 1. The slope path uses the accepted
FVNA-M functions directly, so the control is independent of U1L-1. -/

namespace ReviewCases.FV1DUnifiedAmendment1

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

private def slopePair (widths : Array Int) (i : Fin states.size) : EulerState Int × EulerState Int :=
  let pair (k : Fin 3) :=
    let values := states.map fun q => q k
    let j : Fin values.size := Fin.cast Array.size_map.symm i
    let s := limiterSlope .minmod (nuBackDiff widths values j) (nuFwdDiff widths values j) / Scalar.two
    (values[j] - s, values[j] + s)
  selectEulerPair acceptAll states[i] (triple (pair 0).1 (pair 1).1 (pair 2).1)
    (triple (pair 0).2 (pair 1).2 (pair 2).2)

private def acceptedPair (widths : Array Int) (i : Fin states.size) :=
  eulerCell .minmod (1 : Int) acceptAll widths states i

private def owner : Fin states.size := ⟨1, by decide⟩

#guard (slopePair #[1] owner).1 0 == 3
#guard (acceptedPair #[1] owner).1 0 == 5

private def entries (pair : EulerState Int × EulerState Int) : List Int × List Int :=
  (List.ofFn pair.1, List.ofFn pair.2)

#guard (List.ofFn fun i : Fin states.size =>
  entries (slopePair #[1, 1, 1] i) == entries (acceptedPair #[1, 1, 1] i)).all id

end ReviewCases.FV1DUnifiedAmendment1
