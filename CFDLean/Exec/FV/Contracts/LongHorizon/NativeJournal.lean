import CFDLean.Exec.FV.Contracts.LongHorizon.NativeOptions
import CaseFile.Sha256
import FV1DUnifiedDriver

/-! The binary64 stage words and ordered native journal for the opt-in F6 path. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open Lean System FV1DDriver

def traceByteCap : Nat := 256 * 1024 * 1024

structure Boundary where
  number : Nat
  words : Json
  digest : String
  bytes : Nat
  members : Array String

structure JournalSpec where
  settings : CaseSettings
  header : Json

structure Segment where
  rows : Array Json
  boundary : Boundary

def frameWords {S : Type} (coords : S → List Float) (state : Array S) : Json :=
  toJson (state.map fun cell => (coords cell).map CaseFile.word)

def stepRow {S : Type} (physics : Physics S) (scale : Float) (coords : S → List Float)
    (branch : Array S → Except String Json) (observed : FixedObservation S) : Except String Json := do
  let inputSlots : _root_.Vector (Fin 6) 3 := #v[0, 1, 3]
  let outputSlots : _root_.Vector Nat 3 := #v[1, 2, 4]
  let saved := observed.saved
  let some dt := E1.value saved.dt | throw "bad-word"
  let start := ((saved.number - 1 : Nat) : ℚ) * dt
  let clocks : _root_.Vector ℚ 3 := #v[start, start + dt, start + dt / 2]
  let visits ← (List.finRange 3).mapM fun i => do
    let input := observed.slots[inputSlots[i]]
    let (speed, cell) ← (physics.radius input).mapError fun _ => "invalid-rate"
    let decisions ← branch input
    return Json.mkObj [("spatial_branches", decisions), ("visit", toJson (i.val + 1)),
      ("exact_input_time", toJson (toString clocks[i])),
      ("input_slot", toJson inputSlots[i].val), ("output_slot", toJson outputSlots[i]),
      ("rate_word", toJson (CaseFile.word speed)), ("rate_cell", toJson cell),
      ("native_cfl_word", toJson (CaseFile.word (saved.dt * speed / scale)))]
  let words := observed.slots.toArray.map (frameWords coords)
  return Json.mkObj [
    ("number", toJson saved.number), ("dt_word", toJson (CaseFile.word saved.dt)),
    ("time_word", toJson (CaseFile.word saved.time)), ("final", toJson saved.final),
    ("native_max_cfl_word", toJson (CaseFile.word saved.cfl)),
    ("input", words[0]!), ("output", words[5]!), ("slots", .arr words), ("fe_visits", toJson visits)]

def journalSpec (settings : CaseSettings) (caseDigest executableDigest : String) (metadata initial : Json) :
    JournalSpec :=
  ⟨settings, Json.mkObj [
    ("schema_version", toJson (1 : Nat)), ("trace_kind", toJson "f6-native-segments"),
    ("case_sha256", toJson caseDigest), ("executable_sha256", toJson executableDigest),
    ("requested_steps", toJson settings.steps), ("segment_steps", toJson settings.segmentSteps),
    ("initial_precision_bits", toJson settings.initialPrecision),
    ("fixed_dt_word", toJson (CaseFile.word settings.dt)), ("word_format", toJson "unsigned-binary64-decimal"),
    ("initial", initial), ("native", metadata)]⟩

private def jsonDigest (value : Json) : String := CaseFile.Sha256.hash value.compress.toUTF8

private def readChecked (path : FilePath) (remaining : Nat) (missing : String) : IO (Json × Nat) := do
  let stat ← try path.symlinkMetadata catch _ => throw (IO.userError missing)
  unless stat.type == .file do throw (IO.userError "invalid-trace-file")
  unless stat.byteSize.toNat ≤ remaining do throw (IO.userError "trace-cap")
  let content ← IO.FS.withFile path .read fun handle => handle.read (remaining + 1).toUSize
  unless content.size ≤ remaining do throw (IO.userError "trace-cap")
  let some text := String.fromUTF8? content | throw (IO.userError "invalid-trace-encoding")
  let parsed ← IO.ofExcept (Json.parse text)
  return (parsed, content.size)

private def publish (directory : FilePath) (name : String) (text : String) : IO Unit := do
  let serial ← IO.monoNanosNow
  let process ← IO.Process.getPID
  let staging := directory / s!".pending-{process}-{serial}"
  IO.FS.createDir staging
  let temporary := staging / "entry"
  try
    IO.FS.writeFile temporary text
    IO.FS.rename temporary (directory / name)
  finally
    if ← temporary.pathExists then IO.FS.removeFile temporary
    IO.FS.removeDir staging

private def boundaryZero (spec : JournalSpec) (bytes : Nat) : IO Boundary := do
  let initial ← IO.ofExcept (spec.header.getObjVal? "initial")
  return ⟨0, initial, jsonDigest spec.header, bytes, #[]⟩

/-- Only complete segment files are published. The checkpoint root is
immutable, so an interrupted temporary write leaves the previous prefix
readable in its original order. -/
def startJournal (directory : FilePath) (spec : JournalSpec) : IO Boundary := do
  if let some parent := directory.parent then IO.FS.createDirAll parent
  IO.FS.createDir directory
  let text := spec.header.compress ++ "\n"
  unless text.utf8ByteSize ≤ traceByteCap do throw (IO.userError "trace-cap")
  publish directory "checkpoint.json" text
  boundaryZero spec text.utf8ByteSize

def openJournal (directory : FilePath) (spec : JournalSpec) : IO Boundary := do
  let (actual, bytes) ← readChecked (directory / "checkpoint.json") traceByteCap "missing-checkpoint"
  let benchmark (header : Json) := (header.getObjVal? "native").bind
    (·.getObjVal? "pde_benchmark") |>.toOption
  unless benchmark actual == benchmark spec.header do throw (IO.userError "pde-benchmark-metadata")
  for (field, problem) in [("case_sha256", "case-identity"), ("executable_sha256", "executable-identity"),
      ("native", "geometry-identity"), ("initial", "native-replay-mismatch")] do
    unless (actual.getObjVal? field).toOption == (spec.header.getObjVal? field).toOption do throw (IO.userError problem)
  let precision ← IO.ofExcept ((actual.getObjVal? "initial_precision_bits").bind Json.getNat?)
  if precision > 8192 then throw (IO.userError "precision-cap")
  if precision < spec.settings.initialPrecision then throw (IO.userError "precision-downgrade")
  unless actual == spec.header do throw (IO.userError "checkpoint-evidence-mismatch")
  boundaryZero spec bytes

def segmentEnd (spec : JournalSpec) (incoming : Boundary) : Nat :=
  min spec.settings.steps (incoming.number + spec.settings.segmentSteps)

private def segmentName (spec : JournalSpec) (incoming : Boundary) : String :=
  s!"segment-{incoming.number / spec.settings.segmentSteps}.json"

private def manifestPayload (spec : JournalSpec) (members : Array String) : Json :=
  Json.mkObj [("schema_version", toJson (1 : Nat)),
    ("checkpoint_sha256", toJson (jsonDigest spec.header)),
    ("segments", toJson (members.mapIdx fun index digest =>
      Json.mkObj [("index", toJson index), ("sha256", toJson digest)]))]

private def manifestName : FilePath := "manifest.json"

def readManifest (directory : FilePath) (spec : JournalSpec) (root : Boundary) :
    IO (Array String × Nat) := do
  let path := directory / manifestName
  -- With the root published, a crash before the first index publication
  -- leaves a valid zero-step checkpoint and at most one unpublished segment.
  unless ← path.pathExists do
    if ← (directory / "segment-1.json").pathExists then throw (IO.userError "missing-manifest")
    return (#[], 0)
  let (record, bytes) ← readChecked path (min (1024*1024) (traceByteCap - root.bytes)) "missing-manifest"
  let payload ← IO.ofExcept (record.getObjVal? "payload")
  unless (← IO.ofExcept (record.getObjVal? "sha256")) == toJson (jsonDigest payload) do
    throw (IO.userError "manifest-digest")
  let entries ← IO.ofExcept ((payload.getObjVal? "segments").bind Json.getArr?)
  let cap := (spec.settings.steps + spec.settings.segmentSteps - 1) / spec.settings.segmentSteps
  unless entries.size ≤ cap do throw (IO.userError "duplicate-segment")
  let mut members := #[]
  let mut seen : Std.HashSet String := {}
  for index in [:entries.size] do
    let row := entries[index]!
    let digest ← IO.ofExcept ((row.getObjVal? "sha256").bind Json.getStr?)
    if seen.contains digest then throw (IO.userError "duplicate-segment")
    unless (← IO.ofExcept (row.getObjVal? "index")) == toJson index do
      throw (IO.userError "segment-order")
    seen := seen.insert digest
    members := members.push digest
  unless payload == manifestPayload spec members do throw (IO.userError "checkpoint-evidence-mismatch")
  return (members, bytes)

private def clockWord (spec : JournalSpec) (steps : Nat) : Json :=
  toJson (CaseFile.word (steps.toFloat * spec.settings.dt))

private def checkRows (spec : JournalSpec) (incoming : Boundary) (rows : Array Json) : Except String Json := do
  unless rows.size != 0 do throw "empty-segment"
  unless incoming.number + rows.size == segmentEnd spec incoming do throw "segment-length"
  let mut prior := incoming.words
  for index in [:rows.size] do
    let row := rows[index]!
    let step := incoming.number + index + 1
    unless (← row.getObjVal? "number") == toJson step do throw "segment-order"
    unless (← row.getObjVal? "time_word") == toJson (CaseFile.word (step.toFloat * spec.settings.dt)) do
      throw "clock-continuity"
    unless (← row.getObjVal? "dt_word") == toJson (CaseFile.word spec.settings.dt) &&
        (← row.getObjVal? "final") == toJson (step == spec.settings.steps) do
      throw "clock-continuity"
    let slots ← (← row.getObjVal? "slots").getArr?
    let visits ← (← row.getObjVal? "fe_visits").getArr?
    unless slots.size == 6 && visits.size == 3 do throw "stage-count"
    unless (← row.getObjVal? "input") == prior && slots[0]! == prior &&
        (← row.getObjVal? "output") == slots[5]! do throw "native-replay-mismatch"
    prior := slots[5]!
  return prior

private def segmentPayload (spec : JournalSpec) (incoming : Boundary) (rows : Array Json) : Json :=
  let finish := incoming.number + rows.size
  Json.mkObj [
    ("predecessor_sha256", toJson incoming.digest), ("start", toJson incoming.number),
    ("end", toJson finish),
    ("input_clock_word", clockWord spec incoming.number), ("output_clock_word", clockWord spec finish),
    ("initial_precision_bits", toJson spec.settings.initialPrecision),
    ("exact_start", toJson (toString ((incoming.number : ℚ) * spec.settings.exactDt))),
    ("exact_end", toJson (toString ((finish : ℚ) * spec.settings.exactDt))), ("steps", .arr rows)]

/-- Position in a bound run. The slot denotes the last completed or the refused slot
as identified by `stage`, and is absent while validating the run header. -/
def progressPosition (spec : JournalSpec) (phase stage : String) (completed : Nat)
    (slot : Option Nat) (precision elapsedMs : Nat) : Json :=
  let native := (spec.header.getObjVal? "native").toOption.getD .null
  let route := Json.mkObj <| ["driver", "model", "reconstruction"].map fun key =>
    (key, (native.getObjVal? key).toOption.getD .null)
  Json.mkObj [("phase", toJson phase), ("stage", toJson stage), ("route", route),
    ("prefix", toJson completed), ("slot", toJson slot),
    ("exact_time", toJson (toString ((completed : ℚ) * spec.settings.exactDt))),
    ("precision_bits", toJson precision), ("elapsed_attempt_milliseconds", toJson elapsedMs)]

def appendSegment (directory : FilePath) (spec : JournalSpec) (incoming : Boundary)
    (rows : Array Json) : IO Boundary := do
  let words ← IO.ofExcept (checkRows spec incoming rows)
  let payload := segmentPayload spec incoming rows
  let digest := jsonDigest payload
  let text := (Json.mkObj [("sha256", toJson digest), ("payload", payload)]).compress ++ "\n"
  let bytes := incoming.bytes + text.utf8ByteSize
  let members := incoming.members.push digest
  let index := manifestPayload spec members
  let indexText := (Json.mkObj [("sha256", toJson (jsonDigest index)), ("payload", index)]).compress ++ "\n"
  unless bytes + indexText.utf8ByteSize ≤ traceByteCap do throw (IO.userError "trace-cap")
  publish directory (segmentName spec incoming) text
  publish directory manifestName.toString indexText
  return ⟨incoming.number + rows.size, words, digest, bytes, members⟩

def readSegment (directory : FilePath) (spec : JournalSpec) (incoming : Boundary)
    (indexedDigest : String) (indexBytes : Nat) : IO Segment := do
  let remaining := traceByteCap - incoming.bytes - indexBytes
  let (encoded, size) ← readChecked (directory / segmentName spec incoming) remaining "missing-segment"
  let payload ← IO.ofExcept (encoded.getObjVal? "payload")
  let digest := jsonDigest payload
  unless (← IO.ofExcept (encoded.getObjVal? "sha256")) == toJson digest && indexedDigest == digest do
    throw (IO.userError "segment-digest")
  if digest == incoming.digest then throw (IO.userError "duplicate-segment")
  unless (← IO.ofExcept (payload.getObjVal? "start")) == toJson incoming.number do
    throw (IO.userError "segment-order")
  unless (← IO.ofExcept (payload.getObjVal? "predecessor_sha256")) == toJson incoming.digest do
    throw (IO.userError "checkpoint-evidence-mismatch")
  let precision ← IO.ofExcept ((payload.getObjVal? "initial_precision_bits").bind Json.getNat?)
  if precision > 8192 then throw (IO.userError "precision-cap")
  if precision < spec.settings.initialPrecision then throw (IO.userError "precision-downgrade")
  if precision != spec.settings.initialPrecision then throw (IO.userError "checkpoint-evidence-mismatch")
  let rows ← IO.ofExcept ((payload.getObjVal? "steps").bind Json.getArr?)
  let words ← IO.ofExcept (checkRows spec incoming rows)
  unless payload == segmentPayload spec incoming rows do throw (IO.userError "clock-continuity")
  return ⟨rows, ⟨incoming.number + rows.size, words, digest, incoming.bytes + size, incoming.members.push digest⟩⟩

/-- Store proof evidence beside the native journal. Existing evidence is
untrusted and must match a fresh complete replay before it can be reused. -/
def bindWitnesses (directory : FilePath) (report : Json) : IO Json := do
  let witnesses := (report.getObjVal? "enclosure_witnesses").toOption.getD .null
  let .obj entries := report | throw (IO.userError "invalid-report")
  let summary := Json.mkObj (entries.toList.filter (·.1 != "enclosure_witnesses"))
  if witnesses.isNull then return summary
  let raw key := IO.ofExcept (report.getObjVal? key)
  let dataBytes ← IO.ofExcept ((report.getObjVal? "trace_data_bytes").bind Json.getNat?)
  let indexBytes := (← (directory / manifestName).metadata).byteSize.toNat
  let payload := Json.mkObj [("schema_version", toJson (1 : Nat)),
    ("case_sha256", ← raw "case_sha256"), ("executable_sha256", ← raw "executable_sha256"),
    ("last_segment_sha256", ← raw "last_segment_sha256"), ("prefix", ← raw "prefix"),
    ("enclosures", witnesses)]
  let digest := jsonDigest payload
  let file := "enclosure-witness.json"
  let expected := Json.mkObj [("sha256", toJson digest), ("payload", payload)]
  let remaining := traceByteCap - dataBytes - indexBytes
  if ← (directory / file).pathExists then
    let (observed, _) ← readChecked (directory / file) remaining "missing-enclosure-witness"
    unless observed == expected do throw (IO.userError "checkpoint-evidence-mismatch")
  else
    let text := expected.compress ++ "\n"
    unless text.utf8ByteSize ≤ remaining do throw (IO.userError "trace-cap")
    publish directory file text
  return summary.setObjVal! "enclosure_witness_sha256" (toJson digest)

end CFDLean.Exec.FV.Contracts.LongHorizon
