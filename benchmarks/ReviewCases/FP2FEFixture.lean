import CFDLean.Exec.FV.Contracts.APriori

open CFDLean.Exec.FV.Contracts.APriori

/-- Print the exact Lean majorants used by the independent common-fixture replay. -/
def main : IO Unit := do
  let bound := forwardEuler (17/16) (1/4) (1/32)
  IO.println (toString bound.error)
  IO.println (toString bound.peak)
  IO.println (toString (forwardEuler 1 (16/2^1074) (1/2^1074)).peak)
