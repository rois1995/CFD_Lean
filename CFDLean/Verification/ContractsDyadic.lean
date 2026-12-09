import CFDLean.Exec.FV.Contracts.DyadicEvidence

namespace CFDLean.Exec.FV.Contracts.Certification

open E1.Interval

example (width : Float) (m : Method) (limits : Limits) (u : Array Float) (observations : Array Step) :
    checkDyadic (.shadow width m) 80 observations.size limits 0 0 u observations = none := rfl

/-- fv1d v0.2.0, uniform four-cell FE with dt=1/32 and starting means [-1,0,1,1/2]. -/
private def initialWords : Array UInt64 := #[0xbff0000000000000, 0x0000000000000000, 0x3ff0000000000000, 0x3fe0000000000000]

private def prefixWords : Array (Array UInt64) := #[
  #[0xbfeac00000000000, 0x0000000000000000, 0x3fecc00000000000, 0x3fdc000000000000],
  #[0xbfe7083000000000, 0x3f6bc00000000000, 0x3fea1db000000000, 0x3fd99d8000000000],
  #[0xbfe437f7ff1b0000, 0x3f7f7d5308000000, 0x3fe7f34b89a30000, 0x3fd80b639ed00000],
  #[0xbfe1ff08a103310e, 0x3f88b02f499076a5, 0x3fe624789185efc9, 0x3fd6ef9ea4adfed4]]

/-- Native regression. The quantitative guarantees themselves are Lean theorems. -/
private def nativeControls : IO Unit := do
  let trace : Array Step := prefixWords.map fun w => ⟨1/32, w.map Float.ofBits⟩
  let changed := trace.modify 3 fun s =>
    { s with output := s.output.modify 0 (fun w => Float.ofBits (w.toBits ^^^ 1)) }
  let check := fun obs budget => checkDyadic (.burgers (1/4) .forwardEuler) 80 4
    ⟨1/262144, budget⟩ 0 0 (initialWords.map Float.ofBits) obs
  let some (.ok reports) := check trace (1/262144) | throw (IO.userError "observed FE run rejected")
  unless reports.length == 5 do throw (IO.userError "wrong prefix count")
  let some final := reports.getLast? | throw (IO.userError "missing final report")
  unless final.error == 871751/37778931862957161709568 && (27/2^61 : Rat) ≤ final.error do
    throw (IO.userError "wrong final bound on the four-cell fixture")
  let some (.error word) := check changed (1/262144) | throw (IO.userError "changed last word accepted")
  unless word.reason == .wordBinding && word.step == 4 do throw (IO.userError "wrong word failure")
  let some (.error budget) := check trace 0 | throw (IO.userError "zero error budget accepted")
  unless budget.reason == .errorBudget && budget.step == 4 do throw (IO.userError "wrong budget failure")

#eval nativeControls

end CFDLean.Exec.FV.Contracts.Certification
