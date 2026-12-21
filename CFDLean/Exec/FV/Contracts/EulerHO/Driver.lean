import CFDLean.Exec.FV.Contracts.EulerHO.PeriodicRun
import CFDLean.Exec.FV.Contracts.EulerBoundary.Driver

/-! Case dispatch and replay for the compiled F9 entry points. -/

namespace F9Driver

open Lean System
open CFDLean.Exec.FV.Contracts.EulerHO
open CFDLean.Exec.FV.Contracts.EulerBoundary (reportCap)

def selected : String → Bool := stageCaseSelected

private def failure (reason : String) (extra : List (String × Json)) : IO UInt32 := do
  let (status, code) :=
    if reason.startsWith "interval-inconclusive" ||
        ["wave-bound-vacuum-inconclusive", "speed-rounding-inconclusive"].contains reason then
      ("inconclusive", 3)
    else if ["report-limit", "physical-step-scope", "wave-bound-pressure-budget"].contains reason then
      ("resource-exhausted", 4)
    else ("refused", 2)
  IO.println (Json.mkObj (extra ++ [
    ("schema_version", toJson (1 : Nat)), ("kind", toJson "f9-stage-v1"), ("status", toJson status),
    ("guarantee", toJson false), ("reason", toJson reason)])).compress
  return code

def fail (reason : String) : IO UInt32 := failure reason []

private def runFailure (error : PhysicalRunFailure) : IO UInt32 :=
  failure error.stage.problem.reason [
    ("step", toJson error.step), ("fe_label", toJson error.stage.label),
    ("incidence", toJson error.stage.face), ("external", toJson error.stage.external)]

private def captureFile (directory : FilePath) : FilePath := directory / "f9-trace.json"

private def prepare (bytes : ByteArray) : Except String Json := do
  unless bytes.size ≤ reportCap do throw "report-limit"
  let json ← F8Driver.asJson bytes
  unless selectsStageCase json do throw "f9-case-required"
  return json

private def execute (readPlanar : CaseFile.Obj → CaseFile.D CaseFile.Planar.Case)
    (gauss : FaceIntegration 3) (dimension : Nat) (json : Json) : Except PhysicalRunFailure Json := do
  if (json.getObjVal? "boundary_condition").isOk then
    let config ← (decodePhysicalStage dimension json).mapError fun reason => ⟨0, ⟨{ reason }, 0, none, false⟩⟩
    runPhysical config gauss
  else
    runPeriodic readPlanar dimension json gauss

private def report (run : Json) (caseSha binarySha : String) : Json :=
  let payload := (run.setObjVal! "case_sha256" (toJson caseSha)).setObjVal!
    "executable_sha256" (toJson binarySha)
  Json.mkObj [
    ("schema_version", toJson (1 : Nat)), ("kind", toJson "f9-stage-v1"),
    ("trace_sha256", toJson (CaseFile.Sha256.hash payload.compress.toUTF8)),
    ("guarantee", toJson false), ("run", payload)]

def generateWith (readPlanar : CaseFile.Obj → CaseFile.D CaseFile.Planar.Case)
    (gauss : FaceIntegration 3) (dimension : Nat) (bytes : ByteArray)
    (options : Option RunOutput.Options) : IO UInt32 := do
  let some options := options | return ← fail "output-required"
  let config ← match prepare bytes with
    | .error reason => return ← fail reason
    | .ok options => pure options
  try
    let binarySha ← F7Driver.binaryDigest
    let body ← match execute readPlanar gauss dimension config with
      | .error error => return ← runFailure error
      | .ok body => pure body
    let trace := report body (CaseFile.Sha256.hash bytes) binarySha
    unless trace.compress.utf8ByteSize ≤ reportCap do return ← fail "report-limit"
    let path ← F8Driver.writeCaptureAt (captureFile options.directory) trace
    IO.println (Json.mkObj [
      ("schema_version", toJson (1 : Nat)), ("kind", toJson "f9-stage-v1"), ("status", toJson "complete"),
      ("guarantee", toJson false), ("trace", toJson path.toString)]).compress
    return 0
  catch error =>
    failure "f9-output-error" [("detail", toJson (toString error))]

private def verifyWith (readPlanar : CaseFile.Obj → CaseFile.D CaseFile.Planar.Case)
    (gauss : FaceIntegration 3) (dimension : Nat) (file directory : FilePath) : IO UInt32 := do
  try
    let bytes ← F8Driver.readBounded file reportCap
    let config ← match prepare bytes with
      | .error reason => return ← fail reason
      | .ok options => pure options
    let input ← F8Driver.readBounded (captureFile directory) (reportCap + 1)
    unless input.size ≤ reportCap + 1 do return ← fail "report-limit"
    let observed ← match F8Driver.asJson input with
      | .error _ => return ← fail "invalid-f9-trace"
      | .ok report => pure report
    let binarySha ← F7Driver.binaryDigest
    let run := (observed.getObjVal? "run").toOption.getD .null
    unless (observed.getObjVal? "kind").toOption == some (toJson "f9-stage-v1") &&
        (observed.getObjVal? "schema_version").toOption == some (toJson (1 : Nat)) do
      return ← fail "f9-report-schema"
    unless (observed.getObjVal? "trace_sha256").toOption ==
        some (toJson (CaseFile.Sha256.hash run.compress.toUTF8)) do
      return ← fail "trace-integrity-mismatch"
    unless (run.getObjVal? "dimension").toOption == some (toJson dimension) do
      return ← fail "dimension-mismatch"
    unless (run.getObjVal? "executable_sha256").toOption == some (toJson binarySha) do
      return ← fail "executable-mismatch"
    let caseSha := CaseFile.Sha256.hash bytes
    unless (run.getObjVal? "case_sha256").toOption == some (toJson caseSha) do
      return ← fail "case-mismatch"
    let body ← match execute readPlanar gauss dimension config with
      | .error error => return ← runFailure error
      | .ok body => pure body
    unless (report body caseSha binarySha).compress == observed.compress do
      return ← fail "f9-stage-ledger-mismatch"
    IO.println (Json.mkObj [
      ("schema_version", toJson (1 : Nat)), ("kind", toJson "f9-stage-v1"), ("status", toJson "verified"),
      ("guarantee", toJson false), ("level", toJson "binary64-replay")]).compress
    return 0
  catch error =>
    failure "f9-replay-error" [("detail", toJson (toString error))]

def commandWith (readPlanar : CaseFile.Obj → CaseFile.D CaseFile.Planar.Case)
    (gauss : FaceIntegration 3) (dimension : Nat) (args : List String) : IO UInt32 :=
  match args with
  | ["--case", file, "--f9-verify", dir] | ["--f9-verify", dir, "--case", file] =>
    if file.startsWith "--" || dir.startsWith "--" then fail "incompatible-options"
    else verifyWith readPlanar gauss dimension ⟨file⟩ ⟨dir⟩
  | _ => fail "incompatible-options"

private def productionReadPlanar (root : CaseFile.Obj) : CaseFile.D CaseFile.Planar.Case :=
  CaseFile.Planar.decode2With root true

private def productionQuadrature : FaceIntegration 3 :=
  fun model weights transfers =>
    CFDLean.Exec.FV.CartesianWeno.integratePoints model weights.get transfers.get

def generate := generateWith productionReadPlanar productionQuadrature

def command := commandWith productionReadPlanar productionQuadrature

end F9Driver
