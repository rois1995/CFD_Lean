import CFDLean.Exec.FV.Contracts.EulerBoundary.RunReport

/-! Installed capture, replay, and standalone face controls for physical Euler cases. -/

namespace F8Driver

open Lean System
open CFDLean.Exec CFDLean.Exec.FV.Contracts.EulerBoundary
open CFDLean.Exec.FV.Contracts.Multidimensional.NativeReplay (rawWord fitSize)

def asJson (bytes : ByteArray) : Except String Json := do
  let some text := String.fromUTF8? bytes | throw "invalid-utf8"
  Json.parse text

def selected (text : String) : Bool :=
  ((Json.parse text).bind fun root => do
    let boundary ← root.getObjVal? "boundary_condition"
    (← boundary.getObjVal? "kind").getStr?).toOption == some "euler-physical-v1"

private def printFailure (reason : String) (extra : List (String × Json)) : IO UInt32 := do
  let inconclusive := reason.startsWith "interval-inconclusive"
  let exhausted := reason == "report-limit"
  let status := if inconclusive then "inconclusive" else if exhausted then "resource-exhausted" else "refused"
  IO.println (Json.mkObj ([
    ("schema_version", toJson (1 : Nat)), ("status", toJson status),
    ("reason", toJson reason), ("guarantee", toJson false)] ++ extra)).compress
  return if inconclusive then 3 else if exhausted then 4 else 2

def fail (reason : String) : IO UInt32 := printFailure reason []

private def failureFields (problem : FaceFailure) : List (String × Json) :=
  [("field", toJson (problem.field.map (·.name))), ("sample_attempts", toJson (problem.attempts.map (·.name)))]

private def runFailure (c : PhysicalCase) (f : RunFailure)
    (extra : List (String × Json) := []) : IO UInt32 :=
  let patch := if f.stage.external then f.stage.face.bind fun index =>
    if h : index < c.mesh.outside then some (c.patch ⟨index, h⟩).name else none
    else none
  printFailure f.stage.problem.reason ([
    ("step", toJson f.step), ("fe_label", toJson f.stage.label), ("incidence", toJson f.stage.face),
    ("external", toJson f.stage.external), ("patch", toJson patch),
    ("covered_prefix", toJson (if f.covered.isSome then f.step else 0))] ++ failureFields f.stage.problem ++ extra)

private def decode (dimension : Nat) (bytes : ByteArray) : Except String PhysicalCase := do
  unless bytes.size ≤ reportCap do throw "report-limit"
  decodePhysical dimension (← asJson bytes)

private def captureFile (directory : FilePath) : FilePath := directory / "f8-trace.json"

def readBounded (path : FilePath) (limit : Nat) : IO ByteArray :=
  IO.FS.withFile path .read fun handle => handle.read (limit+1).toUSize

def writeCaptureAt (path : FilePath) (result : Json) : IO FilePath := do
  if let some directory := path.parent then IO.FS.createDirAll directory
  let temporary : FilePath := ⟨path.toString ++ ".part"⟩
  IO.FS.writeFile temporary (result.compress ++ "\n")
  IO.FS.rename temporary path
  return path

private def writeCapture (directory : FilePath) (result : Json) : IO FilePath :=
  writeCaptureAt (captureFile directory) result

def generate (dimension : Nat) (bytes : ByteArray) (options : Option RunOutput.Options) : IO UInt32 := do
  let some options := options | return ← fail "output-required"
  let c ← match decode dimension bytes with
    | .error reason => return ← printFailure reason [("scope", toJson "case")]
    | .ok c => pure c
  try
    let binarySha ← F7Driver.binaryDigest
    let result ← match runReport c (CaseFile.Sha256.hash bytes) binarySha with
      | .error e =>
        let some covered := e.covered | return ← runFailure c e
        let path ← writeCapture options.directory covered
        return ← runFailure c e [("trace", toJson path.toString)]
      | .ok report => pure report
    let path ← writeCapture options.directory result
    IO.println (Json.mkObj [("schema_version", toJson (1 : Nat)), ("status", toJson "complete"),
      ("steps", toJson c.steps), ("trace", toJson path.toString)]).compress
    return 0
  catch e =>
    return ← printFailure "physical-output-error" [("detail", toJson (toString e))]

private def get (j : Json) (name : String) : Json := (j.getObjVal? name).toOption.getD Json.null

private def compareStages (expected actual : Array Json) : Except String Unit := do
  unless expected.size == actual.size do throw "stage-count-mismatch"
  for i in [:expected.size] do
    let e := expected[i]!
    let a := actual[i]!
    unless get e "label" == get a "label" do throw "stage-order-mismatch"
    unless get e "time_word" == get a "time_word" do throw "boundary-time-mismatch"
    let boundaries := (get e "boundary").getArr?.toOption.getD #[]
    let other := (get a "boundary").getArr?.toOption.getD #[]
    unless boundaries.size == other.size do throw "boundary-incidence-mismatch"
    for j in [:boundaries.size] do
      let f := boundaries[j]!
      let g := other[j]!
      unless get f "branch" == get g "branch" do throw "boundary-branch-mismatch"
      unless get f "samples" == get g "samples" do throw "boundary-sample-mismatch"
      unless get f "coefficient_word" == get g "coefficient_word" do throw "boundary-rate-mismatch"
      unless get f "effective_pressure_word" == get g "effective_pressure_word" do
        throw "boundary-transfer-mismatch"
      unless get f "transfer_words" == get g "transfer_words" do throw "boundary-transfer-mismatch"
    unless e == a do throw "native-stage-mismatch"

structure ReportMatch (candidate observed : Json) : Type where
  encoding : observed.compress = candidate.compress

def verifyReport (candidate observed : Json) : Except String (ReportMatch candidate observed) := do
  let original := get candidate "run"
  let data := get observed "run"
  unless get observed "schema_version" == toJson (1 : Nat) do throw "physical-report-schema"
  unless get observed "trace_sha256" ==
    toJson (CaseFile.Sha256.hash data.compress.toUTF8) do throw "trace-integrity-mismatch"
  unless get data "executable_sha256" == get original "executable_sha256" do throw "executable-mismatch"
  unless get data "case_sha256" == get original "case_sha256" do throw "case-mismatch"
  unless get data "mesh_sha256" == get original "mesh_sha256" do throw "mesh-mismatch"
  let steps ← (get original "steps").getArr?
  let received ← (get data "steps").getArr?
  unless steps.size == received.size do throw "prefix-mismatch"
  for i in [:steps.size] do
    let e := steps[i]!
    let a := received[i]!
    unless get e "step" == get a "step" do throw "step-order-mismatch"
    unless get e "dt_word" == get a "dt_word" do throw "timestep-mismatch"
    compareStages (← (get (get e "native") "stages").getArr?) (← (get (get a "native") "stages").getArr?)
    unless e == a do throw "stage-ledger-mismatch"
  if same : observed.compress = candidate.compress then
    return ⟨same⟩
  else throw "run-report-mismatch"

theorem verifyBoundaryRun_sound (c : PhysicalCase) (caseSha binarySha : String)
    {candidate observed : Json} {bound : ReportMatch candidate observed}
    (replayed : runReport c caseSha binarySha = .ok candidate)
    (checked : verifyReport candidate observed = .ok bound) :
    ∃ report, runReport c caseSha binarySha = .ok report ∧ observed.compress = report.compress ∧
      ∃ witness, verifyReport report observed = .ok witness :=
  ⟨candidate, replayed, bound.encoding, bound, checked⟩

private def verify (dimension : Nat) (file directory : FilePath) : IO UInt32 := do
  try
    let bytes ← readBounded file reportCap
    let c ← match decode dimension bytes with
      | .error reason => return ← fail reason
      | .ok c => pure c
    let path := captureFile directory
    let content ← readBounded path (reportCap+1)
    unless content.size ≤ reportCap+1 do return ← fail "report-limit"
    let observed ← match asJson content with
      | .error reason => return ← printFailure "invalid-trace" [("detail", toJson reason)]
      | .ok report => pure report
    let binarySha ← F7Driver.binaryDigest
    unless get (get observed "run") "executable_sha256" == toJson binarySha do
      return ← fail "executable-mismatch"
    let result ← match runReport c (CaseFile.Sha256.hash bytes) binarySha with
      | .error e =>
        let some covered := e.covered | return ← runFailure c e
        match verifyReport covered observed with
        | .error reason => return ← fail reason
        | .ok _ => return ← runFailure c e [
            ("prefix_verified", toJson true), ("trace_sha256", get covered "trace_sha256")]
      | .ok report => pure report
    match verifyReport result observed with
    | .error reason => fail reason
    | .ok _ =>
      IO.println (Json.mkObj [
        ("schema_version", toJson (1 : Nat)), ("status", toJson "verified"),
        ("level", toJson (if c.empirical then "empirical" else "per-step-real-and-native-replay")),
        ("steps_verified", toJson c.steps), ("trace_sha256", get result "trace_sha256")]).compress
      return 0
  catch e =>
    return ← printFailure "physical-replay-error" [("detail", toJson (toString e))]

private def facePolicy : String → Except String Policy
  | "slip-wall-pressure" => .ok (.slipWall .pressure)
  | "slip-wall-reflected" => .ok (.slipWall .reflectedRusanov)
  | "symmetry" => .ok .symmetry
  | "open" => .ok .openBoundary
  | "far-field" => .ok .farField
  | _ => .error "unknown-boundary-policy"

private def faceInput (dimension : Nat) (json : Json) :
    Except String (Float × Mesh2D.Area Float × FV.CartesianEuler.State Float × Policy ×
      (ExteriorField → Option Float)) := do
  let root ← CaseFile.obj "$" json ["schema_version", "gamma_word", "area_words", "owner_words", "policy", "fields"]
  unless (← (← root.req "schema_version").getNat?) == 1 do throw "face-schema-version"
  let gamma ← rawWord (← root.req "gamma_word")
  let area ← (← (← root.req "area_words").getArr?).mapM rawWord
  let state ← (← (← root.req "owner_words").getArr?).mapM rawWord
  let (area, owner) ← if dimension == 1 then do
      let a ← fitSize 1 area
      let u ← fitSize 3 state
      pure ((a[0], (0 : Float)), #v[u.get 0, u.get 1, 0, u.get 2])
    else do
      let a ← fitSize 2 area
      pure ((a[0], a[1]), ← fitSize 4 state)
  let policy ← facePolicy (← (← root.req "policy").getStr?)
  let rawFields := (root.get? "fields").getD (Json.mkObj [])
  let fields ← CaseFile.obj "$.fields" rawFields ["rho", "p", "vx", "vy"]
  let read (f : ExteriorField) := (fields.get? f.name).mapM rawWord
  let rho ← read .rho
  let p ← read .p
  let vx ← read .vx
  let vy ← if dimension == 1 then
    if (fields.get? "vy").isSome then throw "invalid-line-transverse-data" else pure (some 0)
    else read .vy
  return (gamma, area, owner, policy, fun | .rho => rho | .p => p | .vx => vx | .vy => vy)

private def faceControl (dimension : Nat) (file : FilePath) : IO UInt32 := do
  try
    let input ← readBounded file reportCap
    unless input.size ≤ reportCap do return ← fail "report-limit"
    let (gamma, area, u, policy, fields) ← match (asJson input).bind (faceInput dimension) with
      | .error reason => return ← fail reason
      | .ok value => pure value
    let model := FV.CartesianEuler.model gamma Float.abs Float.sqrt max (admissibleFloat gamma)
    let native ← match prepareNativeBoundary model gamma area u policy fields with
      | .error reason => return ← printFailure reason.reason (failureFields reason)
      | .ok value => pure value
    let exactResult := do
      let g ← exactWord gamma
      let a ← exactArea area
      let q ← exactState u
      let speed ← exactWord native.coefficient
      let p := Mesh2D.Euler.pressure g q
      let pWall := if native.resolved.reflected then reflectedPressure g a speed q else p
      let b := (g-1)*Mesh2D.Euler.normalMomentum q a*(pWall/p-1)
      return (pWall, b)
    let wall := match policy, exactResult with
      | .slipWall _, .ok (p, b) | .symmetry, .ok (p, b) =>
        Json.mkObj [("effective_pressure", toJson (toString (p : ℚ))),
          ("entropy_contribution", toJson (toString (b : ℚ)))]
      | _, _ => Json.null
    let values := nativeWords native.transfer
    let output := if dimension == 1 then #[values[0]!, values[1]!, values[3]!] else values
    IO.println (Json.mkObj [
      ("schema_version", toJson (1 : Nat)), ("status", toJson "computed"),
      ("classification", toJson native.resolved.name), ("transfer_words", toJson output),
      ("coefficient_word", toJson (CaseFile.word native.coefficient)), ("wall", wall),
      ("sample_attempts", toJson (native.resolved.samples.map (·.1.name)))]).compress
    return 0
  catch e => printFailure "face-control-error" [("detail", toJson (toString e))]

def command (dimension : Nat) (args : List String) : IO UInt32 :=
  match args with
  | ["--f8-face-check", path] => faceControl dimension ⟨path⟩
  | ["--case", file, "--f8-verify", dir] | ["--f8-verify", dir, "--case", file] =>
    verify dimension ⟨file⟩ ⟨dir⟩
  | _ => fail "incompatible-options"

end F8Driver
