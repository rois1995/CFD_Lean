import CFDLean.Exec.FV.Contracts.EulerHO.PeriodicRun
import CFDLean.Exec.FV.Contracts.EulerBoundary.Driver

/-! Case dispatch and replay for the compiled F9 entry points. -/

namespace F9Driver

open Lean System
open CFDLean.Exec.FV.Contracts.EulerHO


def selected : String → Bool := stageCaseSelected

private def caseLimit : Nat := 64 * 1024 * 1024

/-- Capture persists the minified bytes and a single LF. -/
def captureFits (diskLimit payloadBytes : Nat) : Bool := withinStageLimit diskLimit payloadBytes

private def failure (profile : StageProfile) (reason : String) (extra : List (String × Json)) : IO UInt32 := do
  let (status, code) :=
    if reason.startsWith "interval-inconclusive" ||
        ["wave-bound-vacuum-inconclusive", "speed-rounding-inconclusive"].contains reason then
      ("inconclusive", 3)
    else if ["report-limit", "polygon-geometry-scope", "physical-step-scope", "wave-bound-pressure-budget"].contains reason ||
        (profile == .spatial && ["physical-mesh-scope", "f9-spatial-chart-scope"].contains reason) then
      ("resource-exhausted", 4)
    else ("refused", 2)
  IO.println (Json.mkObj (extra ++ [
    ("schema_version", toJson (1 : Nat)), ("kind", toJson profile.evidence), ("status", toJson status),
    ("guarantee", toJson false), ("reason", toJson reason)])).compress
  return code

def fail (reason : String) : IO UInt32 := failure .stage reason []

private def runFailure (profile : StageProfile) (error : PhysicalRunFailure) : IO UInt32 :=
  let location := (error.stage.problem.node.toList.map fun j => ("node", toJson j)) ++
    (error.stage.problem.cell.toList.map fun i => ("cell", toJson i))
  failure profile error.stage.problem.reason ([
    ("step", toJson error.step), ("fe_label", toJson error.stage.label),
    ("incidence", toJson error.stage.face), ("external", toJson error.stage.external)] ++ location)

private def captureFile (directory : FilePath) : FilePath := directory / "f9-trace.json"

private def prepare (bytes : ByteArray) : Except String Json := do
  unless bytes.size ≤ caseLimit do throw "report-limit"
  let json ← F8Driver.asJson bytes
  unless selectsStageCase json do throw "f9-case-required"
  return json

private def execute (readPlanar : CaseFile.Obj → CaseFile.D CaseFile.Planar.Case)
    (gauss : FaceIntegration 3) (dimension : Nat) (profile : StageProfile)
    (json : Json) (expansion : Option Nat := none) (expandAll : Bool := false) :
    Except PhysicalRunFailure StageRun := do
  let refuse (reason : String) : PhysicalRunFailure := ⟨0, ⟨{ reason }, 0, none, false⟩⟩
  if profile == .spatial && (dimension != 2 || !(json.getObjVal? "boundary_condition").isOk) then
    throw (refuse "f9-spatial-requires-indexed-plane")
  if (json.getObjVal? "boundary_condition").isOk then
    let config ← (decodePhysicalStageWith dimension profile json).mapError fun reason => ⟨0, ⟨{ reason }, 0, none, false⟩⟩
    runPhysical { config with expansion, expandAll } gauss
  else
    runPeriodic readPlanar dimension json gauss profile expansion expandAll

private def report (profile : StageProfile) (run : Json) (caseSha binarySha : String) : Json :=
  let payload := (run.setObjVal! "case_sha256" (toJson caseSha)).setObjVal!
    "executable_sha256" (toJson binarySha)
  Json.mkObj [
    ("schema_version", toJson (1 : Nat)), ("kind", toJson profile.evidence),
    ("trace_sha256", toJson (CaseFile.Sha256.hash payload.compress.toUTF8)),
    ("guarantee", toJson false), ("run", payload)]

private def generateProfile (readPlanar : CaseFile.Obj → CaseFile.D CaseFile.Planar.Case)
    (gauss : FaceIntegration 3) (dimension : Nat) (profile : StageProfile) (bytes : ByteArray)
    (options : Option RunOutput.Options) : IO UInt32 := do
  let refuse reason := failure profile reason []
  let some options := options | return ← refuse "output-required"
  let config ← match prepare bytes with
    | .error reason => return ← refuse reason
    | .ok options => pure options
  let selected := requestedStageProfile config
  if profile == .stage && selected == .spatial then return ← refuse "f9-spatial-requires-command"
  let profile := if profile == .stage then selected else profile
  let refuse reason := failure profile reason []
  unless profile == selected do return ← refuse "f9-report-schema"
  try
    let binarySha ← F7Driver.binaryDigest
    let body ← match execute readPlanar gauss dimension profile config with
      | .error error => return ← runFailure profile error
      | .ok body => pure body
    let trace := report profile body.body (CaseFile.Sha256.hash bytes) binarySha
    unless captureFits profile.diskLimit trace.compress.utf8ByteSize do return ← refuse "report-limit"
    let path ← F8Driver.writeCaptureAt (captureFile options.directory) trace
    IO.println (Json.mkObj [
      ("schema_version", toJson (1 : Nat)), ("kind", toJson profile.evidence), ("status", toJson "complete"),
      ("guarantee", toJson false), ("trace", toJson path.toString)]).compress
    return 0
  catch error =>
    failure profile "f9-output-error" [("detail", toJson (toString error))]

def generateWith (readPlanar : CaseFile.Obj → CaseFile.D CaseFile.Planar.Case)
    (gauss : FaceIntegration 3) (dimension : Nat) (bytes : ByteArray) (options : Option RunOutput.Options) :
    IO UInt32 :=
  generateProfile readPlanar gauss dimension .stage bytes options

/-- Compare the complete canonical report regenerated from the executed stage body. -/
def verifyEulerHOReport (profile : StageProfile) (body observed : Json) (caseSha binarySha : String) :
    Except String Unit :=
  if (report profile body caseSha binarySha).compress == observed.compress then .ok ()
  else .error "f9-stage-ledger-mismatch"

theorem _root_.CFDLean.Exec.FV.Contracts.EulerHO.verify_euler_ho_sound
    (profile : StageProfile) (body observed : Json) (caseSha binarySha : String)
    (accepted : verifyEulerHOReport profile body observed caseSha binarySha = .ok ()) :
    (report profile body caseSha binarySha).compress = observed.compress := by
  by_cases same : (report profile body caseSha binarySha).compress = observed.compress
  · exact same
  · simp [verifyEulerHOReport, same] at accepted

private def verifyWith (readPlanar : CaseFile.Obj → CaseFile.D CaseFile.Planar.Case)
    (gauss : FaceIntegration 3) (dimension : Nat) (file directory : FilePath)
    (expansion : Option (Nat × FilePath) := none) (batchOutput : Option FilePath := none) : IO UInt32 := do
  let bytes ← try F8Driver.readBounded file caseLimit catch error =>
    return ← failure .stage "f9-replay-error" [("detail", toJson (toString error))]
  let config ← match prepare bytes with
    | .error reason => return ← fail reason
    | .ok options => pure options
  let profile := requestedStageProfile config
  let refuse reason := failure profile reason []
  if (expansion.isSome || batchOutput.isSome) && profile != .compact then return ← refuse "f9-expand-requires-compact"
  if profile == .spatial && dimension != 2 then return ← refuse "f9-spatial-requires-indexed-plane"
  try
    let input ← F8Driver.readBounded (captureFile directory) profile.diskLimit
    unless input.size ≤ profile.diskLimit do return ← refuse "report-limit"
    let observed ← match F8Driver.asJson input with
      | .error _ => return ← refuse "invalid-f9-trace"
      | .ok report => pure report
    let binarySha ← F7Driver.binaryDigest
    let run := (observed.getObjVal? "run").toOption.getD .null
    unless (observed.getObjVal? "kind").toOption == some (toJson profile.evidence) &&
        (observed.getObjVal? "schema_version").toOption == some (toJson (1 : Nat)) do
      return ← refuse "f9-report-schema"
    unless (observed.getObjVal? "trace_sha256").toOption ==
        some (toJson (CaseFile.Sha256.hash run.compress.toUTF8)) do
      return ← refuse "trace-integrity-mismatch"
    unless (run.getObjVal? "dimension").toOption == some (toJson dimension) do
      return ← refuse "dimension-mismatch"
    unless (run.getObjVal? "executable_sha256").toOption == some (toJson binarySha) do
      return ← refuse "executable-mismatch"
    let caseSha := CaseFile.Sha256.hash bytes
    unless (run.getObjVal? "case_sha256").toOption == some (toJson caseSha) do
      return ← refuse "case-mismatch"
    if let some (index, _) := expansion then
      let steps := ((run.getObjVal? "steps").bind Json.getArr?).toOption.getD #[]
      unless index < steps.size do return ← refuse "f9-expand-step-out-of-range"
    let body ← match execute readPlanar gauss dimension profile config (expansion.map Prod.fst) batchOutput.isSome with
      | .error error => return ← runFailure profile error
      | .ok body => pure body
    if let .error reason := verifyEulerHOReport profile body.body observed caseSha binarySha then
      return ← refuse reason
    if let some (index, output) := expansion then
      let some step := body.expandedStep | return ← refuse "f9-expand-step-out-of-range"
      let expanded := Json.mkObj [
        ("schema_version", toJson (1 : Nat)), ("kind", toJson "f9-stage-expanded-v1"),
        ("level", toJson "binary64-replay"), ("guarantee", toJson false),
        ("trace_sha256", (observed.getObjVal? "trace_sha256").toOption.getD .null),
        ("case_sha256", toJson caseSha), ("executable_sha256", toJson binarySha),
        ("step_index", toJson index), ("step", step),
        ("step_sha256", toJson (CaseFile.Sha256.hash step.compress.toUTF8))]
      unless captureFits profile.diskLimit expanded.compress.utf8ByteSize do return ← refuse "report-limit"
      let _ ← F8Driver.writeCaptureAt (output / "f9-expanded-step.json") expanded
    let mut verified := Json.mkObj [
      ("schema_version", toJson (1 : Nat)), ("kind", toJson profile.evidence), ("status", toJson "verified"),
      ("guarantee", toJson false), ("level", toJson "binary64-replay")]
    if let some output := batchOutput then
      let some rows := body.expandedBatch | return ← refuse "report-limit"
      let some compact := ((run.getObjVal? "steps").bind Json.getArr?).toOption
        | return ← refuse "f9-incomplete-batch"
      unless rows.size == compact.size do return ← refuse "f9-incomplete-batch"
      let steps := rows.mapIdx fun index step => Json.mkObj [
        ("step_index", toJson index), ("step", step),
        ("step_sha256", toJson (CaseFile.Sha256.hash step.compress.toUTF8))]
      let expanded := Json.mkObj [
        ("schema_version", toJson (1 : Nat)), ("kind", toJson "f9-stage-expanded-batch-v1"),
        ("status", toJson "verified"), ("level", toJson "binary64-replay"), ("guarantee", toJson false),
        ("trace_sha256", (observed.getObjVal? "trace_sha256").toOption.getD .null),
        ("mesh_sha256", (run.getObjVal? "mesh_sha256").toOption.getD .null),
        ("case_sha256", toJson caseSha), ("executable_sha256", toJson binarySha),
        ("step_count", toJson rows.size), ("steps", .arr steps)]
      let serialized := expanded.compress
      unless captureFits expandedBatchLimit serialized.utf8ByteSize do return ← refuse "report-limit"
      let pid ← IO.Process.getPID
      let path := output / "f9-expanded-batch.json"
      try
        let staged ← F8Driver.writeCaptureAt (output / s!".f9-expanded-batch-{pid}.json") expanded
        IO.FS.rename staged path
      catch error =>
        return ← failure profile "f9-batch-write-error" [("detail", toJson (toString error))]
      verified := (verified.setObjVal! "batch" (toJson path.toString)).setObjVal!
        "batch_sha256" (toJson (CaseFile.Sha256.hash serialized.toUTF8))
    IO.println verified.compress
    return 0
  catch error =>
    failure profile "f9-replay-error" [("detail", toJson (toString error))]

def expansionIndex (text : String) : Option Nat :=
  if text == "0" then some 0
  else match text.toList with
    | first :: rest =>
      if '1' ≤ first && first ≤ '9' && rest.all (fun c => '0' ≤ c && c ≤ '9') then text.toNat?
      else none
    | [] => none

def commandWith (readPlanar : CaseFile.Obj → CaseFile.D CaseFile.Planar.Case)
    (gauss : FaceIntegration 3) (dimension : Nat) (args : List String) : IO UInt32 :=
  match args with
  | ["--case", file, "--f9-verify", dir] | ["--f9-verify", dir, "--case", file] =>
    if file.startsWith "--" || dir.startsWith "--" then fail "incompatible-options"
    else verifyWith readPlanar gauss dimension ⟨file⟩ ⟨dir⟩
  | ["--case", file, "--f9-verify", dir, "--f9-expand-step", index, "--output", output] => do
    if file.startsWith "--" || dir.startsWith "--" || output.startsWith "--" then
      return ← fail "incompatible-options"
    let some index := expansionIndex index | return ← fail "invalid-f9-expand-index"
    verifyWith readPlanar gauss dimension ⟨file⟩ ⟨dir⟩ (some (index, ⟨output⟩))
  | ["--case", file, "--f9-verify", dir, "--f9-expand-all-steps", "--output", output] => do
    if file.startsWith "--" || dir.startsWith "--" || output.startsWith "--" then
      return ← fail "incompatible-options"
    verifyWith readPlanar gauss dimension ⟨file⟩ ⟨dir⟩ none (some ⟨output⟩)
  | _ => fail "incompatible-options"

private def productionReadPlanar (root : CaseFile.Obj) : CaseFile.D CaseFile.Planar.Case :=
  CaseFile.Planar.decode2With root true

private def productionQuadrature : FaceIntegration 3 :=
  fun model weights transfers =>
    CFDLean.Exec.FV.CartesianWeno.integratePoints model weights.get transfers.get

def generate := generateWith productionReadPlanar productionQuadrature

def command := commandWith productionReadPlanar productionQuadrature

/-- The spatial study enters before the driver's historical unbounded case read. -/
def spatialCommand : List String → IO UInt32
  | ["--case", file, "--f9-spatial", "--output", directory] => do
    if file.startsWith "--" || directory.startsWith "--" then
      return ← failure .spatial "incompatible-options" []
    let bytes ← try F8Driver.readBounded ⟨file⟩ caseLimit catch error =>
      return ← failure .spatial "f9-input-error" [("detail", toJson (toString error))]
    generateProfile productionReadPlanar productionQuadrature 2 .spatial bytes
      (some { directory := ⟨directory⟩, every := 1, e1Budget := none, e1sBudget := none })
  | _ => failure .spatial "incompatible-options" []

end F9Driver
