import CFDLean.Exec.FV.Contracts.EulerHO.NativeSubcellRate

open CFDLean.Exec.FV.Contracts.EulerHO

private def probe (dt : Rat) : Bool :=
  let visits : Array (RateOccurrence 2) := #[⟨0, 1, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩]
  (checkSubcellRates #v[1/2, 1/2] visits dt 1).isOk

#guard probe (1/4)
#guard !probe (17/64)
