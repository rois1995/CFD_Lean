import CFDLean.Exec.FV.Contracts.LongHorizon.NativeJournal
import CFDLean.Exec.FV.Contracts.LongHorizon.NativeVerification

/-! Native F6 capture and checkpoint continuation use one scheduled driver action. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open Lean System FV1DDriver

structure RunInputs (S : Type) where
  physics : Physics S
  options : NumericalOptions
  scale : Float
  initial : Array S
  coords : S → List Float
  branches : Array S → Except String Json
  prepare : Option (LegacyPreparation physics)
  sourceDigest : String
  metadata : Json

structure NativeRun (S : Type) where
  inputs : RunInputs S
  spec : JournalSpec
  plan : Plan

def makeNativeRun {S : Type} (inputs : RunInputs S) (settings : CaseSettings) : IO (NativeRun S) := do
  let executable ← IO.FS.readBinFile "/proc/self/exe"
  let spec := journalSpec settings inputs.sourceDigest (CaseFile.Sha256.hash executable)
    inputs.metadata (frameWords inputs.coords inputs.initial)
  let plan ← IO.ofExcept (planExplicitFixed inputs.options inputs.physics settings.dt inputs.initial)
  return ⟨inputs, spec, plan⟩

/-- The uniform scalar reconstruction applies van Leer to the unscaled
backward and forward differences. Record the sign of that exact product. -/
private def burgersLineLimiterSign (u : Array Float) (i : Fin u.size) : Bool :=
  let backward := u[i] - u[CFDLean.Exec.prevIdx i]
  let forward := u[CFDLean.Exec.nextIdx i] - u[i]
  CFDLean.Exec.ScalarSign.isPos (backward * forward)

private def recordedBranches {S : Type} (inputs : RunInputs S) (state : Array S) : Except String Json := do
  let native (key : String) := (inputs.metadata.getObjVal? key).toOption
  if native "driver" == some (toJson "fv1d") && native "model" == some (toJson "burgers") then
    match native "reconstruction" with
    | some (.str "muscl") =>
      let words ← state.mapM fun value => do
        let [word] := inputs.coords value | throw "shape"
        return word
      return toJson (Array.ofFn (burgersLineLimiterSign words))
    | some (.str "weno-js5") => return toJson "all-weno-points-used"
    | _ => inputs.branches state
  else inputs.branches state

private def collect {S : Type} (run : NativeRun S) (cursor : FixedCursor S) (finish : Nat) :
    IO (FixedCursor S × Array Json) := do
  let inputs := run.inputs
  let rows ← IO.mkRef (#[] : Array Json)
  let next ← IO.ofExcept (← evolveCapturedFixed inputs.physics inputs.options run.plan inputs.scale cursor finish
    (fun observation => do
      let record ← IO.ofExcept (stepRow inputs.physics inputs.scale inputs.coords (recordedBranches inputs) observation)
      rows.modify (·.push record)) inputs.prepare)
  return (next, ← rows.get)

/-- Replay complete prefixes from genesis before authorizing a native resume.
The consumer can also check arithmetic while segment data is still resident. -/
def replayNative {S : Type} (run : NativeRun S) (directory : FilePath)
    (observe : Boundary → Segment → IO Unit := fun _ _ => pure ()) :
    IO (FixedCursor S × Boundary) := do
  let spec := run.spec
  let mut cursor : FixedCursor S := ⟨0, 0, run.inputs.initial, {}⟩
  let mut boundary ← openJournal directory spec
  let (members, indexBytes) ← readManifest directory spec boundary
  for digest in members do
    let segment ← readSegment directory spec boundary digest indexBytes
    let (next, replayed) ← collect run cursor segment.boundary.number
    unless replayed == segment.rows do throw (IO.userError "native-replay-mismatch")
    observe boundary segment
    cursor := next
    boundary := segment.boundary
  return (cursor, boundary)

private def withJournalLock {α : Type} (directory : FilePath) (exclusive : Bool)
    (action : IO α) : IO α := do
  let checkpoint := directory / "checkpoint.json"
  unless ← checkpoint.pathExists do throw (IO.userError "missing-checkpoint")
  IO.FS.withFile checkpoint .read fun handle => do
    unless ← handle.tryLock exclusive do throw (IO.userError "journal-busy")
    try
      action
    finally
      handle.unlock

def captureNative {S : Type} (run : NativeRun S) (directory : FilePath)
    (resume : Option FilePath) (stopAfter : Option Nat) : IO (Json × UInt32) := do
  let started ← IO.monoMsNow
  let settings := run.spec.settings
  let stop := stopAfter.getD settings.steps
  unless stop > 0 && stop ≤ settings.steps && (stop == settings.steps || stop % settings.segmentSteps == 0) do
    throw (IO.userError "invalid-segment-stop")
  match resume with
  | none => do
    let _ ← startJournal directory run.spec
  | some root =>
    unless (← IO.FS.realPath root) == (← IO.FS.realPath (directory / "checkpoint.json")) do
      throw (IO.userError "checkpoint-identity")
  withJournalLock directory true do
    if ← (directory / "enclosure-witness.json").pathExists then
      let (report, code) ← verifyArithmetic run.spec fun audit => Prod.snd <$> replayNative run directory audit
      unless code == 0 do throw (IO.userError "checkpoint-evidence-mismatch")
      let _ ← bindWitnesses directory report
    let (initial, incoming) ← replayNative run directory
    unless incoming.number ≤ stop do throw (IO.userError "invalid-segment-stop")
    let mut cursor := initial
    let mut boundary := incoming
    let position (boundary : Boundary) (stage : String) : IO Json := do
      let elapsed := (← IO.monoMsNow) - started
      return progressPosition run.spec "capture" stage boundary.number
        (if boundary.number == 0 then none else some 5) 53 elapsed
    IO.eprintln (← position boundary "capture-entry").compress
    while boundary.number < stop do
      let (next, rows) ← collect run cursor (segmentEnd run.spec boundary)
      try
        boundary ← appendSegment directory run.spec boundary rows
      catch
      | .userError "trace-cap" =>
        let stopInfo ← position boundary "before-segment-publication"
        return (Json.mkObj [("schema_version", toJson (1 : Nat)),
          ("status", toJson "resource-exhausted"), ("reason", toJson "trace-cap"),
          ("first_stop", stopInfo), ("attempted_segment_end", toJson (segmentEnd run.spec boundary)),
          ("initial_replay_precision_bits", toJson settings.initialPrecision)], 4)
      | error => throw error
      cursor := next
      IO.eprintln (← position boundary "segment-committed").compress
    let elapsed : ℚ := (boundary.number : ℚ) * settings.exactDt
    return (addShockSummary settings.shockBenchmark elapsed (Json.mkObj [
      ("schema_version", toJson (1 : Nat)), ("status", toJson "unverified"),
      ("capture_status", toJson (if boundary.number == settings.steps then "complete" else "partial")),
      ("prefix", toJson boundary.number), ("exact_time", toJson (toString elapsed)),
      ("native_time_word", toJson (CaseFile.word cursor.time)), ("last_segment_sha256", toJson boundary.digest)]), 0)

def rejectNative (reason : String) : IO UInt32 := do
  let exhausted := ["trace-cap", "step-cap", "segment-step-cap", "precision-cap"].contains reason
  let code : UInt32 := if exhausted then 4 else 2
  IO.println (Json.mkObj [("schema_version", toJson (1 : Nat)),
    ("status", toJson (if exhausted then "resource-exhausted" else "invalid")),
    ("reason", toJson reason)]).compress
  return code

def runCaptureCommand {S : Type} (inputs : RunInputs S) (settings : CaseSettings) (command : Command) :
    IO UInt32 := do
  try
    let run ← makeNativeRun inputs settings
    let (result, code) ← match command with
      | .capture directory resume stopAfter =>
        captureNative run directory resume stopAfter
      | .verify directory => withJournalLock directory true do
        let (report, code) ← verifyArithmetic run.spec fun audit => Prod.snd <$> replayNative run directory audit
        return (← bindWitnesses directory report, code)
    IO.println result.compress
    return code
  catch err =>
    let reason := match err with
      | .userError reason => reason
      | other => toString other
    rejectNative reason

end CFDLean.Exec.FV.Contracts.LongHorizon
