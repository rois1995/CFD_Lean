import CFDLean.Exec.FV.Contracts.EulerHO.FaceFactorPass

open CFDLean.Exec.FV.Contracts.EulerHO

private def limit (candidate : FaceFactors 2 0) : Except String Unit :=
  if candidate.interior[0] + candidate.interior[1] ≤ 3/4 then .ok ()
  else .error "common cell budget"

#guard (match faceFactorPass limit (fun factors _ => limit factors) (.ok ()) with
  | .ok result => result.factors.interior == #v[(3/4 : Rat), 0] &&
    result.probes.size == 2 && result.highFailure == some "common cell budget"
  | .error _ => false)

#guard (match faceFactorPass limit (fun factors _ => limit factors) (.error "invalid low-order seed") with
  | .error "invalid low-order seed" => true
  | _ => false)

private def observedLimit (candidate : FaceFactors 2 0) : Except String (Except String Unit × Nat) :=
  .ok (limit candidate, 0)

private def fatalFirstRefinement (candidate : FaceFactors 2 0) (_ : CFDLean.Exec.FV.Indexed2D.Face 2 0) :
    Except String (Except String Unit × Nat) :=
  if candidate.interior[0] == 1/2 then .error "fatal data at refinement"
  else observedLimit candidate

#guard (match faceFactorPassObserving observedLimit fatalFirstRefinement (.ok ()) id with
  | .error "fatal data at refinement" => true
  | _ => false)

private def observedZero (candidate : FaceFactors 2 0) : Except String (Except String Unit × Nat) :=
  .ok ((if candidate.interior.toArray.all (· == 0) then .ok ()
    else .error "zero budget exhausted"), 0)

#guard (match faceFactorPassObserving observedZero (fun factors _ => observedZero factors) (.ok ()) id with
  | .ok result => result.choice.factors.interior == #v[(0 : Rat), 0] &&
    result.choice.highFailure == some "zero budget exhausted" &&
    result.choice.probes.size == 2 && result.choice.full == ()
  | .error _ => false)
