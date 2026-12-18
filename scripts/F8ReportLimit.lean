import CFDLean.Exec.FV.Contracts.EulerBoundary.RunReport

open Lean CFDLean.Exec.FV.Contracts.EulerBoundary

private def fixture := r#"{
  "schema_version":1,
  "model":{"name":"euler","gamma":1.5},
  "mesh":{"kind":"bounded-1d","left":-1,"right":1,"cells":2,"patches":["west","east"]},
  "initial_condition":{"fields":{"rho":1,"p":1,"vx":0}},
  "boundary_condition":{"kind":"euler-physical-v1","patches":[
    {"name":"west","kind":"far-field","fields":{"rho":"1","p":1,"vx":0}},
    {"name":"east","kind":"far-field","fields":{"rho":1,"p":1,"vx":0}}
  ]},
  "scheme":{"reconstruction":"first-order","flux":"rusanov"},
  "time":{"integrator":"fe","policy":"fixed","dt":0.00390625,"steps":2,"cfl_max":0.5}
}"#

private def check : Except String Unit := do
  let c ← Json.parse fixture >>= decodePhysical 1
  let late ← Json.parse (fixture.replace "\"rho\":\"1\"" "\"rho\":\"if t < 1/256 then 1 else 1/0\"") >>=
    decodePhysical 1
  let a := String.ofList (List.replicate 64 'a')
  let b := String.ofList (List.replicate 64 'b')
  let .ok complete := runReport c a b | throw "complete trace expected"
  let .error refusal := runReport late a b | throw "second-step boundary refusal expected"
  let some partialReport := refusal.covered | throw "missing expected first step"
  let prefixSize := partialReport.compress.utf8ByteSize
  let completeSize := complete.compress.utf8ByteSize
  let .ok exact := runReportWithCap completeSize c a b | throw "complete cap must be inclusive"
  unless exact.compress == complete.compress do throw "complete trace changed at cap"
  let .error cappedEnd := runReportWithCap (completeSize - 1) c a b | throw "complete envelope should exceed cap"
  let expectedEnd := complete.setObjValAs! "status" "partial"
  unless cappedEnd.step == 2 && cappedEnd.stage.problem.reason == "report-limit" &&
      cappedEnd.covered.map Json.compress == some expectedEnd.compress do
    throw "all finished steps must survive if only the complete envelope exceeds the cap"
  for cap in [prefixSize, completeSize - 2] do
    let .error capped := runReportWithCap cap c a b | throw "second step should exceed cap"
    unless capped.step == 1 && capped.stage.problem.reason == "report-limit" &&
        capped.covered.map Json.compress == some partialReport.compress do
      throw "report-limit must retain the exact previous prefix"
  let .error tooSmall := runReportWithCap (prefixSize - 1) c a b | throw "first step should exceed cap"
  unless tooSmall.step == 0 && tooSmall.stage.problem.reason == "report-limit" && tooSmall.covered.isNone do
    throw "a first step one byte too large must be refused without a prefix"
  let .error lateAtCap := runReportWithCap prefixSize late a b | throw "second-step boundary refusal expected"
  unless lateAtCap.stage.problem.reason == refusal.stage.problem.reason &&
      lateAtCap.covered.map Json.compress == some partialReport.compress do
    throw "later native refusal must retain the prefix that exactly fills the cap"

#eval match check with
  | .error msg => throw (IO.userError msg)
  | .ok () => IO.println "F8 report limit retains the exact serializable prefix"
