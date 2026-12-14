import CFDLean.Exec.FV.Contracts.ShadowEvidence
import Lean.Data.Json.FromToJson.Basic

namespace CFDLean.Verification.ContractsShadow

open Lean CFDLean.Exec CFDLean.Exec.E1 CFDLean.Exec.E1.Interval CFDLean.Exec.FV.Contracts.Certification

private def expectReject {α : Type} (result : Except Shadow.Rejection α)
    (reason : Shadow.Failure) (step : Nat) : IO Unit := do
  let .error e := result | throw (IO.userError s!"expected {repr reason} at {step}")
  unless e = ⟨reason, step⟩ do throw (IO.userError s!"unexpected {repr e}")

private def checkFixture (archive : Json) (m : Method) (label : String) (external : Bool) : IO Unit := do
  let source := if external then "external" else "internal"
  let fixture ← IO.ofExcept (archive.getObjVal? (label ++ "_" ++ source))
  let words ← IO.ofExcept (fixture.getObjValAs? (Array (Array (Array Nat))) "words")
  let centers ← IO.ofExcept (fixture.getObjValAs? (Array (Array Int)) "centers")
  let expected ← IO.ofExcept (fixture.getObjValAs? (Array (Array String)) "prefixes")
  let initial : Array Float := #[-1, 0, 1, 0.5]
  let first : Array Int := #[-(2^32), 0, 2^32, 2^31]
  let mode := if external then ShadowCenters.external first centers else .internal
  let mut old := initial
  let mut saved : Array (FV1DDriver.SavedStep Float) := #[]
  for stage in words do
    let some last := stage.back? | throw (IO.userError "missing archived stage")
    let next := last.map (fun x => Float.ofBits x.toUInt64)
    saved := saved.push ⟨saved.size+1, 0, 1/32, 0, false, old, next⟩
    old := next
  let check := fun trace mode norm budget => checkSavedShadow m (1/4) 32 norm budget mode initial trace
  let budget : ℚ := 1/2^18
  let .ok run := check saved mode .weightedL1 budget | throw (IO.userError "archived fixture rejected")
  let reports := (run.checked.initialReport :: run.checked.reports).toArray
  let actual := reports.map fun q => #[toString q.defect, toString q.radius, toString q.nativeDistance, toString q.total]
  unless actual == expected && run.initialPoints == first && run.steps.map (·.center) == centers &&
      run.steps.map (fun s => (Restart.stageWords s.native.stages).map (fun v => v.map UInt64.toNat)) == words do
    throw (IO.userError "saved shadow replay differs from the accepted independent oracle")
  let some final := reports.back? | throw (IO.userError "missing final report")
  let near := final.total - 1/2^62
  let some past := reports.toList.findIdx? (fun q => q.total > near) | throw (IO.userError "budget control")
  expectReject (check saved mode .weightedL1 near) (.native .errorBudget) past
  expectReject (check saved mode .unsupported budget) .norm 0
  expectReject (check saved (.external first (centers.extract 0 2)) .weightedL1 budget) (.native .shape) 3
  expectReject (check saved (.external first (centers.push first)) .weightedL1 budget) (.native .shape) 5
  let broken := saved.modify 3 fun s => {s with output := s.output.modify 0 (fun x => Float.ofBits (x.toBits ^^^ 1))}
  expectReject (check broken mode .weightedL1 budget) (.native .wordBinding) 4
  let wrongTime := saved.modify 3 fun s => {s with dt := 0}
  expectReject (check wrongTime mode .weightedL1 budget) (.native .wordBinding) 4
  expectReject (check saved mode .weightedL1 (-1)) (.native .invalidParameters) 0
  expectReject (checkSavedShadow m (1/4) 15 .weightedL1 budget mode initial saved) (.native .resourceLimit) 0
  let some firstSaved := saved[0]? | throw (IO.userError "missing first archived step")
  expectReject (check (Array.replicate 4097 firstSaved) mode .weightedL1 budget) (.native .resourceLimit) 0
  let negZero := Float.ofBits 0x8000000000000000
  let disconnected := saved.modify 0 fun s => {s with input := s.input.set! 1 negZero}
  expectReject (check disconnected mode .weightedL1 budget) (.native .wordBinding) 1
  let misnumbered := saved.modify 1 fun s => {s with number := 1}
  expectReject (check misnumbered mode .weightedL1 budget) (.native .shape) 2
  let invalidCenter := centers.modify 0 fun frame => frame.set! 0 (-(2^32)-1)
  expectReject (check broken (.external first invalidCenter) .weightedL1 budget) (.native .contractionDomain) 1
  expectReject (check disconnected (.external #[] centers) .weightedL1 budget) (.native .shape) 0
  expectReject (check #[] mode .weightedL1 budget) (.native .resourceLimit) 0

private def controls : IO Unit := do
  let data ← IO.ofExcept (Json.parse (include_str "../../evidence/E1/u5-shadow-replay.json"))
  let archive ← IO.ofExcept (data.getObjVal? "compiled")
  for (m, label) in [(Method.forwardEuler, "fe"), (.ssprk3, "ssprk3")] do
    for external in [false, true] do checkFixture archive m label external
  unless shadowCapacity 32 64 4096 && !shadowCapacity 32 65 4096 &&
      !shadowCapacity 32 1 4097 && !shadowCapacity 32 4097 1 do
    throw (IO.userError "shadow allocation limits differ")

#eval controls

end CFDLean.Verification.ContractsShadow
