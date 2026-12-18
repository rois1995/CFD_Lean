import CFDLean.Exec.FV.Contracts.EulerFace.StageEvidence
import FV1DUnifiedDriver
import RunOutput
import CaseFile
import CaseFile.Planar
import CaseFile.Indexed
import CaseFile.Sha256

/-! Native Euler face-policy dispatch and replay. The legacy entry points supply the case and options. -/

namespace F7Driver

open Lean System CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.FV.Contracts.EulerFace FV1DDriver
open CFDLean.Exec.FV.Contracts.Multidimensional.NativeReplay (field rawWord)

structure CaseSelection where
  policy : SpeedPolicy
  legacyText : String

/-- Remove only the opt-in key, and leave the caller in possession of the original case bytes. -/
def selection (text : String) : Except String (Option CaseSelection) := do
  let .ok json := Json.parse text | return none
  let .ok scheme := json.getObjVal? "scheme" | return none
  let .ok setting := scheme.getObjVal? "rusanov_speed" | return none
  let policy ← match setting.getStr?.toOption.getD "" with
    | "endpoints" => pure SpeedPolicy.endpoints
    | "wave-bound" => pure SpeedPolicy.waveBound
    | "greedy" => pure SpeedPolicy.greedy
    | _ => throw "unknown-speed-policy"
  let fields ← scheme.getObj?
  let legacy := json.setObjVal! "scheme" (Json.obj (fields.erase "rusanov_speed"))
  return some ⟨policy, legacy.compress⟩

def splitVerify (args : List String) : Except String (List String × Option FilePath) :=
  go args [] none
where
  go : List String → List String → Option FilePath → Except String (List String × Option FilePath)
    | [], kept, found => .ok (kept.reverse, found)
    | "--f7-verify" :: path :: tail, kept, none =>
      if path.startsWith "--" then .error "missing-f7-report" else go tail kept (some ⟨path⟩)
    | "--f7-verify" :: _, _, _ => .error "invalid-f7-verify-option"
    | arg :: tail, kept, found => go tail (arg :: kept) found

private def failureReason (message : String) : String :=
  (message.splitOn " ").getLastD message

def fail (message : String) : IO UInt32 := do
  let reason := if (message.splitOn "CFL failure").length > 1 then "stage-cfl-mismatch" else failureReason message
  let (status, code) :=
    if ["ambiguous-admissibility", "ambiguous-entropy-defect", "interval-failure", "wave-bound-vacuum-inconclusive",
        "speed-rounding-inconclusive"].contains reason then ("inconclusive", 3)
    else if ["report-byte-cap", "interval-resource-limit", "interval-endpoint-limit",
        "wave-bound-pressure-budget", "step-limit"].contains reason then ("resource-exhausted", 4)
    else ("refused", 2)
  IO.println (Json.mkObj [("schema_version", toJson (1 : Nat)), ("status", toJson status),
    ("reason", toJson reason), ("detail", toJson message), ("guarantee", toJson false)]).compress
  return code

private def invalid (driver message : String) : IO UInt32 := do
  IO.eprintln s!"{driver}: {message}"
  return 1

private def binaryDigest : IO String := do
  let path ← IO.appPath
  let info ← IO.Process.output {cmd := "sha256sum", args := #["--", path.toString]}
  let hash := (info.stdout.splitOn " ").headD ""
  unless info.exitCode == 0 && hash.length == 64 do throw (IO.userError "executable-mismatch")
  return hash

private def words {S : Type} (route : Route S) (state : S) : Array String :=
  Array.ofFn fun i : Fin 4 => CaseFile.word (route.asEuler state i)

private def boundsJson (evidence : FaceEvidence) : Json :=
  Json.mkObj [("density_lower", toJson (toString evidence.bounds.density.lo)),
    ("pressure_lower", toJson (toString evidence.bounds.pressure.lo)),
    ("phi_lower", toJson (toString evidence.bounds.defect.lo)),
    ("phi_upper", toJson (toString evidence.bounds.defect.hi)),
    ("evidence", toJson (reprStr evidence.kind))]

private def seedJson (seed : WaveChoice) : Json :=
  Json.mkObj [("coefficient_word", toJson (CaseFile.word seed.coefficient)),
    ("pressure_upper", toJson (toString seed.enclosure.trialPressure)),
    ("pressure_residual_lower", toJson (toString seed.enclosure.pressureResidualLower)),
    ("vacuum_gap_lower", toJson (toString seed.enclosure.vacuumGapLower)),
    ("wave_radius_upper", toJson (toString seed.enclosure.radiusUpper))]

private def probeJson (probe : Probe) : Json :=
  let outcome := match probe.outcome with
    | .feasible => "feasible"
    | .refused => "refused"
    | .inconclusive => "inconclusive"
    | .rounding => "rounding"
    | .noImprovement => "no-improvement"
  toJson [toJson (probe.coefficient.map toString), toJson outcome]

private def faceJson {S : Type} (route : Route S) (nativeInput : Array S) (face : StageFace S) : Json :=
  let left := (nativeInput[face.owner]?).map (words route)
  let right := (nativeInput[face.neighbor]?).map (words route)
  Json.mkObj [("owner", toJson face.owner), ("neighbor", toJson face.neighbor),
    ("left_words", toJson left), ("right_words", toJson right),
    ("normal", toJson [toString face.data.normal.1, toString face.data.normal.2]),
    ("measure_word", toJson (CaseFile.word face.length)),
    ("area_words", toJson [CaseFile.word face.area.1, CaseFile.word face.area.2]),
    ("coefficient_word", toJson (CaseFile.word face.selection.coefficient)),
    ("effective_speed", toJson (toString face.selection.effectiveSpeed)),
    ("transfer_words", toJson (words route face.transfer)),
    ("precision_bits", toJson face.selection.precisions),
    ("bounds", boundsJson face.selection.evidence),
    ("wave_seed", face.selection.seed.elim Json.null seedJson),
    ("wave_precision_bits", toJson face.selection.seedPrecisions),
    ("probes", .arr (face.selection.probes.map probeJson))]

private def appendNat (bytes : ByteArray) (value : Nat) : ByteArray := Id.run do
  let size := (value.log2 + 8) / 8
  let mut output := bytes
  for i in [:4] do
    output := output.push (UInt8.ofNat (size >>> (8*i)))
  let mut remaining := value
  for i in [:(size + 7)/8] do
    let mut group := remaining.toUInt64
    for _ in [:min 8 (size-8*i)] do
      output := output.push group.toUInt8
      group := group >>> 8
    remaining := remaining >>> 64
  return output

private def exactStateDigest (states : Array RefState) : String := Id.run do
  let mut bytes := ByteArray.empty
  for q in states do
    for k in List.finRange 4 do
      let x : ℚ := q[k]
      bytes := bytes.push (if x < 0 then 1 else 0)
      bytes := appendNat (appendNat bytes x.num.natAbs) x.den
  return CaseFile.Sha256.hash bytes

private def stageJson {S : Type} (route : Route S) (index : Nat) (native : NativeStage S)
    (reference : ReferenceStage) : Json :=
  let abscissa := (#["0", "1", "1/2"] : Array String)[index]?.getD ""
  Json.mkObj [("forward_euler_stage", toJson (index + 1)), ("step_abscissa", toJson abscissa), ("input_words", toJson (native.input.map (words route))),
    ("forward_words", toJson (native.output.map (words route))),
    ("local_rate_words", toJson (native.prepared.localRates.map CaseFile.word)),
    ("faces", .arr (native.prepared.faces.map (faceJson route native.input))),
    ("exact_step_input_sha256", toJson (exactStateDigest reference.input)),
    ("exact_step_forward_sha256", toJson (exactStateDigest reference.output)),
    ("exact_step_normalized_cfl", toJson (reference.localCfl.map toString)),
    ("reference_face_bounds", .arr (reference.faces.map (boundsJson ∘ VerifiedReferenceFace.evidence)))]

private def nativeTotals {S : Type} (route : Route S) (states : Array S) : Float × Float :=
  route.mesh.cells.foldl (fun (mass, entropy) cell =>
    let q := route.asEuler (states[(route.indices.slot cell).val]?.getD route.model.zero)
    let volume := route.mesh.measure cell
    let pressure := Mesh2D.Euler.pressure route.gamma q
    (mass + volume * q 0, entropy - volume * q 0 * (pressure.log - route.gamma * (q 0).log))) (0, 0)

private def empirical {S : Type} (route : Route S) (method : Method) (dt : Float)
    (input output : Array S) (stages : Array (NativeStage S)) : Json :=
  let (mass₀, entropy₀) := nativeTotals route input
  let (mass₁, entropy₁) := nativeTotals route output
  let diffusion := (stages.mapIdx fun i stage =>
    let factor := if method == .fe then 1 else if i < 2 then 1/6 else 2/3
    factor * dt * stage.prepared.faces.foldl (fun value face =>
      value + face.selection.coefficient *
        ((route.asEuler (stage.input[face.neighbor]?.getD route.model.zero) 0) - (route.asEuler (stage.input[face.owner]?.getD route.model.zero) 0)).abs / 2) 0).foldl (· + ·) 0
  Json.mkObj [("level", toJson "binary64-diagnostic"), ("density_change_word", toJson (CaseFile.word (mass₁-mass₀))),
    ("entropy_change_word", toJson (CaseFile.word (entropy₁-entropy₀))),
    ("density_dissipation_transfer_absolute_integral_word", toJson (CaseFile.word diffusion))]

private def checkedLedger {S : Type} (route : Route S) (dt cflMax : Float)
    (output : Array S) (stages : Array (NativeStage S)) (exact : ReferenceResult) : Except String (Array Json) := do
  unless (stages.all fun s => s.input.all route.model.testAdmissible &&
      s.output.all route.model.testAdmissible) && output.all route.model.testAdmissible do
    throw "inadmissible-stage"
  unless stages.all (fun s =>
    let rate := s.prepared.action.rate
    (dt*rate).isFinite && dt ≤ cflMax / rate) do throw "stage-cfl-mismatch"
  return (Array.zip stages exact.ledger).mapIdx fun i (native, ref) => stageJson route i native ref

private def stepJson {S : Type} (route : Route S) (method : Method)
    (number : Nat) (time dt : Float) (input output : Array S) (stages : Array (NativeStage S))
    (ledger : Array Json) (reference : ReferenceResult) : Json :=
  Json.mkObj [("step", toJson number), ("time_word", toJson (CaseFile.word time)),
    ("dt_word", toJson (CaseFile.word dt)), ("output_words", toJson (output.map (words route))),
    ("exact_step_output_sha256", toJson (exactStateDigest reference.output)),
    ("stages", .arr ledger), ("diagnostics", empirical route method dt input output stages)]

private def physics {S : Type} (route : Route S) (policy : SpeedPolicy) : Physics S :=
  let prepare u := (prepareStage route policy u).map (·.action)
  { valid := route.model.testAdmissible, invalid := "inadmissible-endpoint",
    radius := fun u => match prepare u with
      | .ok stage => .ok (stage.rate, stage.cell)
      | .error _ => .error 0
    fe := fun dt u => match prepare u with
      | .ok stage => stage.forward dt
      | .error _ => u
    blend := blendStates route
    guarded := some prepare }

private def adaptiveDt (options : NumericalOptions) (plan : Plan) (previousTime rate : Float) : Float :=
  let remaining := options.schedule.target.getD 0 - previousTime
  plan.dt.getD (if rate == 0 then remaining else min (options.cfl * 1 / rate) remaining)

private def stepPhysics {S : Type} (route : Route S) (base : Physics S) (recorded : Array (NativeStage S)) : Physics S :=
  let lookup (u : Array S) := recorded.find? (fun stage => stage.input.map (words route) == u.map (words route))
  { base with
    guarded := some (fun u =>
      match lookup u with
      | some matched => pure matched.prepared.action
      | none => throw "stage-input-mismatch")
    fe := fun dt u =>
      match lookup u with
      | some matched => matched.prepared.action.forward dt
      | none => u }

private def header {S : Type} (route : Route S) (policy : SpeedPolicy) (method : Method)
    (binary caseHash : String) : List (String × Json) :=
  [("schema_version", toJson (1 : Nat)), ("status", toJson "accepted"),
   ("executable_sha256", toJson binary), ("case_sha256", toJson caseHash),
   ("dimension", toJson route.dimension), ("requested_policy", toJson policy.name),
   ("actual_policy", toJson policy.name), ("integrator", toJson method.name),
   ("probe_encoding", toJson "ordered-coefficient-and-outcome-v1"),
   ("guarantee", toJson "exact-real-fe-and-ssprk3-face-evidence")]

private def equalField (l r : Json) (name error : String) : Except String Unit := do
  unless (← field l name) == (← field r name) do throw error

private def compareStep (actual expected : Json) : Except String Unit := do
  equalField actual expected "dt_word" "stage-cfl-mismatch"
  let stages ← (← field actual "stages").getArr?
  let target ← (← field expected "stages").getArr?
  unless stages.size == target.size do throw "stage-coverage-mismatch"
  for (left, right) in stages.zip target do
    let faces ← (← field left "faces").getArr?
    let targetFaces ← (← field right "faces").getArr?
    unless faces.size == targetFaces.size do throw "face-coverage-mismatch"
    for (a, b) in faces.zip targetFaces do
      for key in ["owner", "neighbor", "normal", "area_words", "measure_word"] do
        equalField a b key "face-orientation-mismatch"
      for key in ["left_words", "right_words"] do equalField a b key "face-state-mismatch"
      for key in ["coefficient_word", "effective_speed"] do equalField a b key "face-speed-mismatch"
  unless actual == expected do throw "face-evidence-mismatch"

private def reportCap : UInt64 := 67108864

private def readReport (directory : FilePath) : IO (Except String Json) := do
  let path := directory / "f7-face-report.json"
  try
    if (← path.metadata).byteSize > reportCap then return .error "report-byte-cap"
    let bytes ← IO.FS.readBinFile path
    if bytes.size > reportCap.toNat then return .error "report-byte-cap"
    let some text := String.fromUTF8? bytes | return .error "report-encoding"
    return Json.parse text
  catch _ => return .error "report-unavailable"

private def decodeProbeHint (row : Json) : Except String ProbeHint := do
  let items ← row.getArr?
  unless items.size == 2 do throw "face-evidence-mismatch"
  let word ← if items[0]! == Json.null then pure none else
    (rawWord items[0]!).map fun coefficient => some coefficient.toBits
  let outcome ← match ← items[1]!.getStr? with
    | "feasible" => pure ProbeOutcome.feasible
    | "refused" => pure ProbeOutcome.refused
    | "inconclusive" => pure ProbeOutcome.inconclusive
    | "rounding" => pure ProbeOutcome.rounding
    | "no-improvement" => pure ProbeOutcome.noImprovement
    | _ => throw "face-evidence-mismatch"
  return ⟨word, outcome⟩

private def greedyHints (method : Method) (step : Json) : Except String (Array (Array (Array ProbeHint))) := do
  let stages ← (← field step "stages").getArr?
  unless stages.size == (if method == .fe then 1 else 3) do throw "stage-coverage-mismatch"
  stages.mapM fun stage => do
    let faces ← (← field stage "faces").getArr?
    faces.mapM fun f => do
      let probes ← (← field f "probes").getArr?
      probes.mapM decodeProbeHint

private def replayAgainst {S : Type} (route : Route S) (policy : SpeedPolicy) (method : Method)
    (options : NumericalOptions) (initial : Array S) (report : Json) (expectedHeader : Json) : Except String Unit := do
  equalField report expectedHeader "executable_sha256" "executable-mismatch"
  equalField report expectedHeader "case_sha256" "case-mismatch"
  let headerFields ← expectedHeader.getObj?
  for (name, value) in headerFields.toList do
    unless (← field report name) == value do throw "report-header-mismatch"
  let steps ← (← field report "steps").getArr?
  unless !steps.isEmpty do throw "stage-coverage-mismatch"
  let plan ← planRun options 1 (physics route policy) initial
  let mut previousTime := 0.0
  let mut input := initial
  let mut exactTime : ℚ := 0
  for i in [:steps.size] do
    let reported := steps[i]!
    let dt ← rawWord (← field reported "dt_word")
    let t ← rawWord (← field reported "time_word")
    unless dt.isFinite && 0 < dt && t.isFinite && previousTime < t do throw "stage-cfl-mismatch"
    if let some target := options.schedule.target then
      unless dt ≤ target - previousTime || plan.dt.isSome do throw "stage-cfl-mismatch"
    let hints ← if policy == .greedy then some <$> greedyHints method reported else pure none
    let replayed ← replayCheckedStep route policy method (fun first =>
      adaptiveDt options plan previousTime first.action.rate) input hints
    let dtExpected := replayed.dt
    let remaining := options.schedule.target.getD 0 - previousTime
    let tExpected := match plan.count, options.schedule.target with
      | some k, some target => if i + 1 == k then target else (i+1).toFloat * dtExpected
      | some _, none => (i+1).toFloat * dtExpected
      | none, some target => if dtExpected == remaining then target else min target (previousTime + dtExpected)
      | none, none => previousTime + dtExpected
    unless dtExpected.toBits == dt.toBits && tExpected.toBits == t.toBits do throw "stage-cfl-mismatch"
    let output := replayed.output
    let stages := replayed.stages
    let ledger ← checkedLedger route dt options.cflMax output stages replayed.reference
    compareStep reported (stepJson route method (i+1) t dt input output stages ledger replayed.reference)
    exactTime := exactTime + (← decoded dt)
    input := output
    previousTime := t
  unless ((← field report "steps_verified").getNat?) == .ok steps.size do throw "stage-coverage-mismatch"
  if let some target := options.schedule.target then
    unless previousTime.toBits == target.toBits && |exactTime - (← decoded target)| ≤ (1 / 2^50 : ℚ) do
      throw "time-coverage-mismatch"
  if let some count := plan.count then
    unless count == steps.size do throw "time-coverage-mismatch"
  unless (← field report "decoded_final_time") == toJson (toString exactTime) do throw "time-coverage-mismatch"

private def run {S : Type} (route : Route S) (policy : SpeedPolicy) (method : Method) (options : NumericalOptions)
    (initial : Array S) (cells : Array RunOutput.Cell) (caseBytes : ByteArray)
    (output : Option RunOutput.Options) (verify : Option FilePath) : IO UInt32 := do
  let binary ← binaryDigest
  let caseHash := CaseFile.Sha256.hash caseBytes
  let fields := header route policy method binary caseHash
  if let some directory := verify then
    match ← readReport directory with
    | .error reason => return ← fail reason
    | .ok report =>
      match replayAgainst route policy method options initial report (Json.mkObj fields) with
      | .error reason => return ← fail reason
      | .ok () =>
        IO.println (Json.mkObj (fields ++ [("verified", toJson true),
          ("steps_verified", (report.getObjVal? "steps_verified").toOption.getD Json.null)])).compress
        return 0
  let some output := output | return ← fail "f7-output-required"
  let physics := physics route policy
  let plan ← match planRun options 1 physics initial with
    | .ok value => pure value
    | .error reason => return ← fail reason
  let rows := fun (states : Array S) => states.map fun s =>
    if route.dimension == 1 then [route.asEuler s 0, route.asEuler s 1, route.asEuler s 3]
    else (List.finRange 4).map (route.asEuler s)
  let names := if route.dimension == 1 then ["rho", "m", "E"] else ["rho", "mx", "my", "E"]
  let saved ← IO.mkRef (#[] : Array Json)
  let exactTime ← IO.mkRef (0 : ℚ)
  let writer ← RunOutput.start output cells names (rows initial) (fields ++ [
    ("model", toJson "euler"), ("flux", toJson "rusanov"), ("reconstruction", toJson "first-order"),
    ("time_integrator", toJson method.name), ("face_report", toJson "f7-face-report.json")])
  writer.sample 0 0 0 (rows initial) (some options.cfl) none
  let generate : IO (Nat × Float) := do
    let mut size := 0
    let mut time := 0.0
    let mut number := 0
    let mut input := initial
    repeat
      number := number + 1
      if number > maxSteps then throw (IO.userError "step-limit")
      let replayed ← IO.ofExcept (replayCheckedStep route policy method (fun first =>
        adaptiveDt options plan time first.action.rate) input)
      let dt := replayed.dt
      let native := replayed.output
      let stages := replayed.stages
      let ledger ← IO.ofExcept (checkedLedger route dt options.cflMax native stages replayed.reference)
      let (step, _) ← IO.ofExcept (← evolveStep (stepPhysics route physics stages) options plan 1 time number input
        (fun _ => pure ()))
      unless step.dt.toBits == dt.toBits && native.map (words route) == step.output.map (words route) do
        throw (IO.userError "stage-output-mismatch")
      let record := stepJson route method number step.time dt input step.output stages ledger replayed.reference
      size := size + record.compress.utf8ByteSize + 1
      if size > reportCap.toNat then throw (IO.userError "report-byte-cap")
      saved.modify (·.push record)
      exactTime.modify (· + (E1.value dt).getD 0)
      writer.sample number step.time dt (rows step.output) (some options.cfl) (some step.cfl) step.final
      if step.final then return (number, step.time)
      time := step.time
      input := step.output
  let result : Except String (Nat × Float) ← try .ok <$> generate catch error => pure (.error (toString error))
  match result with
  | .error reason => return ← fail reason
  | .ok (count, time) =>
    let records ← saved.get
    let decodedTime ← exactTime.get
    unless count == records.size && 0 < count do return ← fail "stage-coverage-mismatch"
    if let some target := options.schedule.target then
      unless time.toBits == target.toBits && |decodedTime - (E1.value target).getD 0| ≤ (1 / 2^50 : ℚ) do
        return ← fail "time-coverage-mismatch"
    let status := fields ++ [("steps_verified", toJson count), ("decoded_final_time", toJson (toString decodedTime))]
    let report := (Json.mkObj (status ++ [("steps", .arr records)])).compress
    if report.utf8ByteSize + 1 > reportCap.toNat then return ← fail "report-byte-cap"
    IO.FS.writeFile (output.directory / "f7-face-report.json") (report ++ "\n")
    writer.finish count time none
    IO.println (Json.mkObj status).compress
    return 0

private def timeOptions (time : CaseFile.Time) : Except String (Method × NumericalOptions) := do
  let method ← match time.integrator with
    | "fe" => pure Method.fe
    | "ssprk3" => pure Method.ssprk3
    | _ => throw "unsupported-speed-policy-route"
  if time.cflMax > 0.5 then throw "stage-cfl-mismatch"
  let integrator := match method with | .fe => FV1D.TimeIntegrator.forwardEuler | .ssprk3 => .ssprk3
  let schedule := match time.stop with
    | .steps n => Schedule.fixedSteps n
    | .finalTime t => if time.policy == "adaptive" then .adaptive t else .fixedTime t
  return (method, ⟨time.cfl, time.cflMax, integrator, schedule⟩)

private def eligibleOutput (output : Option RunOutput.Options) : Bool :=
  output.all fun o => o.e1Budget.isNone && o.e1sBudget.isNone && o.interval.isNone && o.eulerInterval.isNone

/-- Use the unchanged line parser and mesh resolver before entering the opt-in stage path. -/
def lineCase (validState : Float → FV1D.EulerState Float → Bool)
    (selected : CaseSelection) (bytes : ByteArray) (cells : Option Nat)
    (output : Option RunOutput.Options) (verify : Option FilePath) : IO UInt32 := do
  let c ← match CaseFile.decode selected.legacyText with
    | .ok c => pure c
    | .error e => return ← invalid "fv1d" e
  let .euler gamma := c.model | return ← fail "unsupported-speed-policy-route"
  let .uniform := c.grading | return ← fail "unsupported-speed-policy-route"
  let .firstOrder := c.scheme | return ← fail "unsupported-speed-policy-route"
  if c.snapshotEvery.isSome then return ← fail "f7-case-snapshot-unsupported"
  if c.exact.isSome then return ← fail "f7-exact-solution-unsupported"
  unless c.invariantDomain.isNone && c.flux.isNone && eligibleOutput output do
    return ← fail "unsupported-speed-policy-route"
  let (method, opts) ← match timeOptions c.time with
    | .ok options => pure options
    | .error reason => return ← fail reason
  let resolved ← match CaseFile.resolve c cells (some 0) with
    | .ok value => pure value
    | .error reason => return ← invalid "fv1d" reason
  let count := resolved.mesh.widths.size
  unless 2 ≤ count do return ← fail "unsupported-speed-policy-route"
  let dx := 1 / count.toFloat
  let valid := validState gamma
  let route := lineRoute count dx gamma valid
  let states := resolved.initial.map fun q => FV1D.triple q[0]! q[1]! q[2]!
  let geometry := resolved.mesh.centers.map fun x => ({ x, y := 0, measure := dx, vertices := [] } : RunOutput.Cell)
  run route selected.policy method opts states geometry bytes output verify

/-- Use the unchanged planar parser and its square Cartesian periodic geometry. -/
def planarCase (selected : CaseSelection) (bytes : ByteArray) (cells : Option Nat)
    (output : Option RunOutput.Options) (verify : Option FilePath) : IO UInt32 := do
  let (head, version) ← match CaseFile.Planar.caseHeader selected.legacyText with
    | .ok value => pure value
    | .error e => return ← invalid "fv2d" e
  unless version == 2 && !CaseFile.Indexed.selected head do return ← fail "unsupported-speed-policy-route"
  let c ← match CaseFile.Planar.decode2 head with
    | .ok value => pure value
    | .error e => return ← invalid "fv2d" e
  let .euler gamma := c.model | return ← fail "unsupported-speed-policy-route"
  let .firstOrder := c.scheme | return ← fail "unsupported-speed-policy-route"
  if c.snapshotEvery.isSome then return ← fail "f7-case-snapshot-unsupported"
  if c.exact.isSome then return ← fail "f7-exact-solution-unsupported"
  unless c.shear == 0 && c.invariantDomain.isNone && c.flux.isNone && eligibleOutput output do
    return ← fail "unsupported-speed-policy-route"
  let (method, opts) ← match timeOptions c.time with
    | .ok options => pure options
    | .error reason => return ← fail reason
  let n := cells.getD c.cells
  if h : 2 ≤ n then
    let r ← match CaseFile.Planar.resolve c h with
      | .ok value => pure value
      | .error e => return ← invalid "fv2d" e
    let topology := Periodic2D.generatedTopology n Nat.toFloat 0
    let route := planarRoute r.grid.mesh topology gamma (CaseFile.Planar.eulerAdmissible gamma)
    let sample ← match CaseFile.Planar.Sampled.euler? r.initial with
      | some value => pure value
      | none => return ← invalid "fv2d" "Euler initial state required"
    let q := 1 / n.toFloat
    let geometry := r.grid.centers.toArray.mapIdx fun i (x, y) =>
      ({x, y, measure := q*q, vertices := r.vertices[i]!} : RunOutput.Cell)
    run route selected.policy method opts sample geometry bytes output verify
  else return ← fail "unsupported-speed-policy-route"

end F7Driver
