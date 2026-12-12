import ReviewCases.E1.Trajectory

open CFDLean.Exec ReviewCases.E1.Trajectory

/-- Compile and replay three accepted prefixes with independently computed binary64 words. -/
def main : IO Unit := do
  let initial : Array Float := #[1, 2, 0]
  let budget : Rat := 1 / 4503599627370496
  unless checkTrajectory 3 1 initial 3 budget budget do
    throw (IO.userError "E1 trajectory certificate rejected")
  unless !(checkTrajectory 3 1 initial 3 0 budget) &&
      !(checkTrajectory 3 1 initial 3 budget 0) do
    throw (IO.userError "E1 trajectory accepted a too-small budget")
  let expected : Array (Array UInt64) := #[
    #[0x3feaaaaaaaaaaaab, 0x3ff1555555555556, 0x3ff1555555555555],
    #[0x3fed8e38e38e38e4, 0x3feff1c71c71c71d, 0x3ff1400000000000],
    #[0x3fef489e06522c3f, 0x3fef2e70329161fa, 0x3ff0c478e38e38e4]]
  let mut u := initial
  for words in expected do
    u := FV1D.Compatibility.uniformBurgersFirstOrder 3 1 u
    let observed := u.map Float.toBits
    unless observed == words do
      throw (IO.userError "E1 trajectory binary64 word mismatch")
    IO.println observed
