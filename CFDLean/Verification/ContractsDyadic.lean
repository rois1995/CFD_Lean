import CFDLean.Exec.FV.Contracts.DyadicEvidence

namespace CFDLean.Exec.FV.Contracts.Certification

open E1.Interval FV1D

example (width : Float) (m : Method) (limits : Limits) (u : Array Float) (observations : Array Step) :
    checkDyadic (.shadow width m) 80 observations.size limits 0 0 u observations = none := rfl

/-- fv1d v0.2.0, uniform four-cell FE with dt=1/32 and starting means [-1,0,1,1/2]. -/
private def initialWords : Array UInt64 := #[0xbff0000000000000, 0x0000000000000000, 0x3ff0000000000000, 0x3fe0000000000000]

private def prefixWords : Array (Array UInt64) := #[
  #[0xbfeac00000000000, 0x0000000000000000, 0x3fecc00000000000, 0x3fdc000000000000],
  #[0xbfe7083000000000, 0x3f6bc00000000000, 0x3fea1db000000000, 0x3fd99d8000000000],
  #[0xbfe437f7ff1b0000, 0x3f7f7d5308000000, 0x3fe7f34b89a30000, 0x3fd80b639ed00000],
  #[0xbfe1ff08a103310e, 0x3f88b02f499076a5, 0x3fe624789185efc9, 0x3fd6ef9ea4adfed4]]

private def expectReject (res : Option (Except Rejection (List Summary))) (reason : Failure)
    (index : Nat) : IO Unit := do
  let some (.error e) := res | throw (IO.userError s!"expected {repr reason} at {index}")
  unless e.reason == reason && e.step == index do throw (IO.userError s!"unexpected {repr e}")

private def oneStepControl {p : Path} (w : Witness p) (old next : Array Float)
    (precision : Nat) : IO Unit := do
  let check := fun output => checkDyadic w precision 1 ⟨1/256, 1/256⟩ (1/8) (1/2) old #[⟨1/32, output⟩]
  let some (.ok reports) := check next | throw (IO.userError "qualified one-step fixture rejected")
  unless reports.length == 2 do throw (IO.userError "wrong one-step coverage")
  expectReject (check (next.modify 0 (fun x => Float.ofBits (x.toBits ^^^ 1)))) .wordBinding 1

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
  expectReject (check trace (final.error - 1/2^80)) .errorBudget 4
  let scalar := initialWords.map Float.ofBits
  let rk3 := burgersStep .firstOrder .ssprk3 (.uniform (1/4 : Float)) (1/32) scalar
  oneStepControl (.burgers (1/4) .ssprk3) scalar rk3 80
  let muscl := burgersStep (.muscl .minmod) .forwardEuler (.uniform (1/4 : Float)) (1/32) scalar
  oneStepControl (.muscl (1/4) .minmod .forwardEuler) scalar muscl 2
  let gas : Array Float := #[1, 0, 1/2, 2, 0, 1]
  let gasNext := packEuler (eulerStep .firstOrder .forwardEuler (.uniform (1/4 : Float)) 2 Float.sqrt
    (fun _ => true) (1/32) (unpackEuler gas))
  oneStepControl (.euler 2 (1/4) .forwardEuler) gas gasNext 2
  let gasCheck := fun cf cm state => checkDyadic (.euler 2 (1/4) .forwardEuler) 2 1
    ⟨1/256, 1/256⟩ cf cm state #[⟨1/32, gasNext⟩]
  expectReject (gasCheck (1/2) (1/8) gas) .invalidParameters 0
  expectReject (gasCheck (1/8) (1/2) (gas.push 0)) .shape 0
  let capacity := fun (obs : Array Step) => checkDyadic (.burgers (1/4) .forwardEuler) 80 obs.size
    ⟨1/256, 1/256⟩ 0 0 scalar obs
  expectReject (capacity #[]) .resourceLimit 0
  expectReject (capacity (Array.replicate 257 ⟨1/32, scalar⟩)) .resourceLimit 0
  expectReject (checkDyadic (.burgers (1/4) .ssprk3) 2 1 ⟨1/256, 1/256⟩ 0 0 scalar #[⟨1/32, rk3⟩])
    .resourceLimit 0

#eval nativeControls

end CFDLean.Exec.FV.Contracts.Certification
