import CFDLean.Exec.FV.Contracts.EulerHO.PeriodicRun
import CFDLean.Exec.FV.Contracts.EulerBoundary.Driver

/-! Case dispatch and replay for the compiled F9 entry points. -/

namespace F9Driver

open Lean System
open CFDLean.Exec.FV.Contracts.EulerHO
open CFDLean.Exec.FV.Contracts.EulerBoundary (RefusalSite RefusalPass MeanBudgetSite)


def selected : String → Bool := stageCaseSelected

private def caseLimit : Nat := 64 * 1024 * 1024

/-- Capture persists the minified bytes and a single LF. -/
def captureFits (diskLimit payloadBytes : Nat) : Bool := withinStageLimit diskLimit payloadBytes

private def failureOutcome (profile : StageProfile) (reason : String) : String × UInt32 :=
  if reason.startsWith "interval-inconclusive" ||
      ["wave-bound-vacuum-inconclusive", "speed-rounding-inconclusive"].contains reason then
    ("inconclusive", 3)
  else if ["report-limit", "polygon-geometry-scope", "physical-step-scope", "wave-bound-pressure-budget"].contains reason ||
      (profile == .spatial && ["physical-mesh-scope", "f9-spatial-chart-scope"].contains reason) then
    ("resource-exhausted", 4)
  else ("refused", 2)

private def failure (profile : StageProfile) (reason : String) (extra : List (String × Json)) : IO UInt32 := do
  let (status, code) := failureOutcome profile reason
  IO.println (Json.mkObj (extra ++ [
    ("schema_version", toJson (1 : Nat)), ("kind", toJson profile.evidence), ("status", toJson status),
    ("guarantee", toJson false), ("reason", toJson reason)])).compress
  return code

def fail (reason : String) : IO UInt32 := failure .stage reason []

private def failureLocation (error : PhysicalRunFailure) : List (String × Json) :=
  [("step", toJson error.step), ("fe_label", toJson error.stage.label),
   ("incidence", toJson error.stage.face), ("external", toJson error.stage.external)] ++
    (error.stage.problem.node.toList.map fun j => ("node", toJson j)) ++
    (error.stage.problem.cell.toList.map fun i => ("cell", toJson i))

private def runFailure (profile : StageProfile) (error : PhysicalRunFailure) : IO UInt32 :=
  failure profile error.stage.problem.reason (failureLocation error)

private def siteJson : RefusalSite → Json
  | .interior face node =>
    Json.mkObj [("kind", toJson "interior"), ("face", toJson face), ("node", toJson node)]
  | .boundary face node =>
    Json.mkObj [("kind", toJson "boundary"), ("face", toJson face), ("node", toJson node)]
  | .chain cell axis sample edge reversed =>
    Json.mkObj [("kind", toJson "chain"), ("cell", toJson cell), ("axis", toJson axis),
      ("sample", toJson sample), ("edge", toJson edge), ("area_reversed", toJson reversed)]

private def passName : RefusalPass → String
  | .high => "high"
  | .low => "low"

private def budgetSiteName : MeanBudgetSite → String × Bool
  | .epoForward => ("epo-forward", false)
  | .classicLow => ("classic-low", false)
  | .reconstructionLowWeak => ("reconstruction-low-weak", true)
  | .reconstructionConstantLow => ("reconstruction-constant-low", true)
  | .reconstructionHighUnavailable => ("reconstruction-high-unavailable", true)
  | .reconstructionSearchBaseline => ("reconstruction-search-baseline", true)
  | .reconstructionSelected => ("reconstruction-selected", true)

def refusalReport (profile : StageProfile) (error : PhysicalRunFailure)
    (caseSha binarySha : String) : Option Json := do
  let data := error.stage.problem.evidence
  let time ← data.timeWord
  let reason := error.stage.problem.reason
  let (status, code) := failureOutcome profile reason
  let refusal := Json.mkObj ([("reason", toJson reason), ("status", toJson status),
    ("exit_code", toJson code.toNat)] ++ failureLocation error)
  let payload := Json.mkObj [
    ("profile", toJson profile.evidence), ("case_sha256", toJson caseSha),
    ("executable_sha256", toJson binarySha), ("time_word", toJson time), ("refusal", refusal),
    ("site", (data.site.map siteJson).getD .null), ("pass", toJson (data.pass.map passName)),
    ("branch", toJson data.branch), ("pair", data.pair.getD .null)]
  let (kind, payload) := match data.meanBudget with
    | none => ("f9-refusal-evidence-v1", payload)
    | some diagnostic =>
      let (name, reconstruction) := budgetSiteName diagnostic.site
      if reconstruction then
        let observation := diagnostic.operands.setObjVal! "budget_site" (toJson name)
        ("f9-reconstruction-budget-refusal-evidence-v1", payload.setObjVal! "reconstruction_budget" observation)
      else
        let mean := diagnostic.operands.setObjVal! "weak_mean_site" (toJson name)
        ("f9-mean-budget-refusal-evidence-v1", payload.setObjVal! "mean_budget" mean)
  return Json.mkObj [
    ("kind", toJson kind), ("schema_version", toJson (1 : Nat)),
    ("guarantee", toJson false), ("refusal_evidence", payload),
    ("refusal_evidence_sha256", toJson (CaseFile.Sha256.hash payload.compress.toUTF8))]

def publishRefusalReport (path : FilePath) (report : Json) : IO Unit := do
  let temporary : FilePath := ⟨path.toString ++ ".part"⟩
  try
    if let some parent := path.parent then IO.FS.createDirAll parent
    IO.FS.createDir temporary
    let staging := temporary / "report"
    try
      discard <| F8Driver.writeCaptureAt staging report
      -- Publish complete bytes without replacing a file created after validation.
      IO.FS.hardLink staging path
    finally
      let partialFile : FilePath := ⟨staging.toString ++ ".part"⟩
      if ← partialFile.pathExists then IO.FS.removeFile partialFile
      if ← staging.pathExists then IO.FS.removeFile staging
      IO.FS.removeDir temporary
  catch error =>
    try
      IO.eprintln s!"f9-refusal-evidence: {error}"
    catch _ => pure ()

private def writeRefusalEvidence (path : FilePath) (profile : StageProfile) (error : PhysicalRunFailure)
    (caseSha binarySha : String) : IO Unit := do
  let some report := refusalReport profile error caseSha binarySha | return
  publishRefusalReport path report

private def captureFile (directory : FilePath) : FilePath := directory / "f9-trace.json"

private def prepare (bytes : ByteArray) : Except String Json := do
  unless bytes.size ≤ caseLimit do throw "report-limit"
  let json ← F8Driver.asJson bytes
  unless selectsStageCase json do throw "f9-case-required"
  return json

private def execute (readPlanar : CaseFile.Obj → CaseFile.D CaseFile.Planar.Case)
    (gauss : FaceIntegration 3) (dimension : Nat) (profile : StageProfile)
    (json : Json) (expansion : Option Nat := none) (expandAll : Bool := false)
    (recordMeanRefusal : Bool := false) :
    Except PhysicalRunFailure StageRun := do
  let refuse (reason : String) : PhysicalRunFailure := ⟨0, ⟨{ reason }, 0, none, false⟩⟩
  if profile == .spatial && (dimension != 2 || !(json.getObjVal? "boundary_condition").isOk) then
    throw (refuse "f9-spatial-requires-indexed-plane")
  if (json.getObjVal? "boundary_condition").isOk then
    let config ← (decodePhysicalStageWith dimension profile json).mapError fun reason => ⟨0, ⟨{ reason }, 0, none, false⟩⟩
    runPhysical { config with expansion, expandAll } gauss recordMeanRefusal
  else
    runPeriodic readPlanar dimension json gauss profile expansion expandAll recordMeanRefusal

private def report (profile : StageProfile) (run : Json) (caseSha binarySha : String) : Json :=
  let payload := (run.setObjVal! "case_sha256" (toJson caseSha)).setObjVal!
    "executable_sha256" (toJson binarySha)
  Json.mkObj [
    ("schema_version", toJson (1 : Nat)), ("kind", toJson profile.evidence),
    ("trace_sha256", toJson (CaseFile.Sha256.hash payload.compress.toUTF8)),
    ("guarantee", toJson false), ("run", payload)]

private def generateProfile (readPlanar : CaseFile.Obj → CaseFile.D CaseFile.Planar.Case)
    (gauss : FaceIntegration 3) (dimension : Nat) (profile : StageProfile) (bytes : ByteArray)
    (options : Option RunOutput.Options) (refusalPath : Option FilePath := none) : IO UInt32 := do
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
    let body ← match execute readPlanar gauss dimension profile config (recordMeanRefusal := refusalPath.isSome) with
      | .error error =>
        if let some path := refusalPath then
          writeRefusalEvidence path profile error (CaseFile.Sha256.hash bytes) binarySha
        return ← runFailure profile error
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

private partial def resolvedDestination (path : FilePath) : IO FilePath := do
  if (← path.pathExists) then return ← IO.FS.realPath path
  let some name := path.fileName | return ← IO.FS.realPath path
  let parent ← match path.parent with
    | none => IO.currentDir
    | some dir => resolvedDestination dir
  return (parent / name).normalize

private def distinctRefusalPath (file output sidecar : FilePath) : IO Bool := do
  let temporary : FilePath := ⟨sidecar.toString ++ ".part"⟩
  let casePath ← IO.FS.realPath file
  let trace ← resolvedDestination (captureFile output)
  let tracePart ← resolvedDestination ⟨(captureFile output).toString ++ ".part"⟩
  for path in [sidecar, temporary] do
    if (← path.symlinkMetadata.toBaseIO).isOk then return false
    let target ← resolvedDestination path
    if [casePath, trace, tracePart].contains target then return false
  return true

private def refusalCapture (dimension : Nat) (profile : StageProfile)
    (file directory sidecar : String) : IO UInt32 := do
  let refuse reason := failure profile reason []
  if [file, directory, sidecar].any (·.startsWith "--") then return ← refuse "incompatible-options"
  let input : FilePath := ⟨file⟩
  let output : FilePath := ⟨directory⟩
  let evidence : FilePath := ⟨sidecar⟩
  let bytes ← try F8Driver.readBounded input caseLimit catch error =>
    return ← failure profile "f9-input-error" [("detail", toJson (toString error))]
  unless (prepare bytes).isOk do return ← refuse "incompatible-options"
  let safe ← try distinctRefusalPath input output evidence catch _ => pure false
  unless safe do return ← refuse "incompatible-options"
  generateProfile productionReadPlanar productionQuadrature dimension profile bytes
    (some { directory := output, every := 1, e1Budget := none, e1sBudget := none }) (some evidence)

def refusalCommand (dimension : Nat) : List String → IO UInt32
  | ["--case", file, "--output", directory, "--f9-refusal-evidence", evidence] =>
    refusalCapture dimension .stage file directory evidence
  | ["--case", file, "--f9-spatial", "--output", directory, "--f9-refusal-evidence", evidence] =>
    if dimension == 2 then refusalCapture dimension .spatial file directory evidence
    else fail "incompatible-options"
  | _ => fail "incompatible-options"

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
