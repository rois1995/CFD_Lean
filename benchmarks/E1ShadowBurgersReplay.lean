import CFDLean.Exec.E1.ShadowBurgers
import Lean.Data.Json

open CFDLean.Exec CFDLean.Exec.E1 CFDLean.Exec.E1.Shadow Lean
open CFDLean.Exec.E1.Interval (Method)

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def success {e a : Type} [Repr e] (result : Except e a) : IO a :=
  match result with
  | .ok value => pure value
  | .error reason => throw (IO.userError s!"unexpected failure: {repr reason}")

private def reject {a : Type} (result : Except Shadow.Rejection a) (expected : Shadow.Rejection) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"expected {repr expected}, got acceptance")
  | .error observed => require (observed == expected) s!"expected {repr expected}, got {repr observed}"

private def primitiveControls : IO Unit := do
  let halfGrid : ℚ := 1/2^33
  let lower ← success (constant 32 (-halfGrid))
  let upper ← success (constant 32 halfGrid)
  let zero ← success (fromPoint 32 0)
  let one ← success (fromPoint 32 (2^32))
  require (lower.index == -1 && upper.index == 0 && zero.index == 0 &&
    decodePoint 32 one.index == 1) "signed or exact-grid conversion differs"
  let good ← success (checkedSign (.ok one))
  let nonpositive ← success (checkedSign (.ok lower))
  let zeroSign ← success (checkedSign (.ok zero))
  require (good && !nonpositive && !zeroSign) "audited sign differs"
  let touching : Operand 32 := .ok upper
  let crossing := touching-touching
  match checkedSign touching, checkedSign crossing, (.ok one : Operand 32) / crossing with
  | .error .undecidedSign, .error .undecidedSign, .error .undefinedDivision => pure ()
  | _, _, _ => throw (IO.userError "uncertain sign or division accepted")
  match fromPoint 32 (2^1057), produce 15 .forwardEuler 1 1 #[0] with
  | .error .endpointLimit, .error .resourceLimit => pure ()
  | _, _ => throw (IO.userError "arithmetic resource limit ignored")
  let big ← success (fromPoint 32 (2^232))
  let old := #[Except.ok big, .ok zero, .ok zero]
  let w : Operand 32 := .ok one
  let stage ← success (producerStep .forwardEuler w w old)
  let _ ← success (producerStep .forwardEuler w w stage)
  match producerStep .ssprk3 w w old with
  | .error .endpointLimit => pure ()
  | _ => throw (IO.userError "late-stage endpoint failure ignored")

private def fixtureInitial : Array Float := #[-1, 0, 1, 0.5]
private def fixturePoints : Array ℤ := #[-(2^32), 0, 2^32, 2^31]
private def fixtureBudget : ℚ := 1/2^18

private def produceTrace (method : Method) : IO (Array (Array ℤ)) := do
  let mut center := fixturePoints
  let mut trace := #[]
  for _ in [:4] do
    center ← success (produce 32 method (1/4) (1/32) center)
    trace := trace.push center
  return trace

private def runFixture (method : Method) (centers : Array (Array ℤ)) : IO Json := do
  require (centers.size == 4) "fixture must have four center frames"
  let mut old := fixtureInitial
  let mut steps : Array Shadow.Step := #[]
  for center in centers do
    let stages := Restart.sharedNativeStages method (1/4) (1/32) old
    let record : Restart.Record := ⟨1/32, stages⟩
    steps := steps.push ⟨record, center⟩
    old := record.output
  let runCheck := fun norm budget trace =>
    Shadow.check method 32 norm (1/4) budget SSPRK3.coefficientWords fixtureInitial fixturePoints trace
  let start ← IO.monoNanosNow
  let run ← success (runCheck .weightedL1 fixtureBudget steps)
  let elapsed := (← IO.monoNanosNow) - start
  let reports := (run.initialReport :: run.reports).toArray
  let some final := reports.back? | throw (IO.userError "missing final report")
  let nearBudget := final.total - 1/2^62
  let some exceed := (reports.toList.findIdx? (fun row => row.total > nearBudget))
    | throw (IO.userError "the near-budget fixture no longer exceeds the threshold")
  require (decide (0 ≤ nearBudget)) "near-budget fixture needs a positive final bound"
  reject (runCheck .weightedL1 nearBudget steps) ⟨.native .errorBudget, exceed⟩
  let some first := steps[0]? | throw (IO.userError "missing first step")
  reject (runCheck .unsupported fixtureBudget steps) ⟨.norm, 0⟩
  reject (runCheck .weightedL1 fixtureBudget (steps.set! 0 ⟨first.native, #[]⟩)) ⟨.native .shape, 1⟩
  let outOfBox := first.center.set! 0 (-(2^32)-1)
  reject (runCheck .weightedL1 fixtureBudget (steps.set! 0 ⟨first.native, outOfBox⟩))
    ⟨.native .contractionDomain, 1⟩
  let shifted := first.center.set! 1 (first.center[1]! + 2^20)
  reject (runCheck .weightedL1 fixtureBudget (steps.set! 0 ⟨first.native, shifted⟩))
    ⟨.native .errorBudget, 1⟩
  let changed := first.native.stages.modify 0 (fun s => s.set! 0 0)
  reject (runCheck .weightedL1 fixtureBudget (steps.set! 0 ⟨⟨first.native.dt, changed⟩, first.center⟩))
    ⟨.native .wordBinding, 1⟩
  let badShape := first.native.stages.set! 0 #[]
  reject (runCheck .weightedL1 fixtureBudget (steps.set! 0 ⟨⟨first.native.dt, badShape⟩, first.center⟩))
    ⟨.native .shape, 1⟩
  let rows := reports.map fun q =>
    #[toString q.defect, toString q.radius, toString q.nativeDistance, toString q.total]
  return Json.mkObj [("centers", toJson centers), ("prefixes", toJson rows),
    ("words", toJson (steps.map fun s =>
      (Restart.stageWords s.native.stages).map (fun row => row.map (·.toNat)))),
    ("negative_controls", .bool true), ("checker_ns", toJson elapsed)]

def main (args : List String) : IO Unit := do
  primitiveControls
  let [path] := args | throw (IO.userError "usage: e1ShadowBurgersReplay EXTERNAL_CENTERS.json")
  let json ← success (Json.parse (← IO.FS.readFile path))
  let fe : Array (Array ℤ) ← success (json.getObjValAs? _ "fe")
  let ssp : Array (Array ℤ) ← success (json.getObjValAs? _ "ssprk3")
  let internalFE ← runFixture .forwardEuler (← produceTrace .forwardEuler)
  let internalSSP ← runFixture .ssprk3 (← produceTrace .ssprk3)
  let externalFE ← runFixture .forwardEuler fe
  let externalSSP ← runFixture .ssprk3 ssp
  IO.println (Json.mkObj [("fixed_grid_controls", .bool true),
    ("fe_internal", internalFE), ("ssprk3_internal", internalSSP),
    ("fe_external", externalFE), ("ssprk3_external", externalSSP)]).compress
