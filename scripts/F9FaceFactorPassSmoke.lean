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
