import CFDLean.Exec.FV.Contracts.EulerHO.CorrectionSearch

open CFDLean.Exec.FV.Contracts.EulerHO

private def check (bound factor : Rat) : Except String Unit :=
  if factor ≤ bound then .ok () else .error "inconclusive"

#guard (selectFactor (check 1) ()).1.value == 1
#guard (selectFactor (check 1) ()).2.size == 1
#guard (selectFactor (check (3/8)) ()).1.value == 3/8
#guard (selectFactor (check 0) ()).1.value == 0
#guard (selectFactor (check 0) ()).2.size == 25
