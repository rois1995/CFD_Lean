import CFDLean.Exec.FV.Contracts.HighOrderBinary64.Report
import CFDLean.Exec.FV.Contracts.GuaranteeRequest
import Fp2Native

namespace CFDLean.Exec.FV.Contracts.HighOrderBinary64

open Lean
open Certification (GuaranteeRequest HighOrderRequest Path highOrderRequestKey)
open FV1DDriver (SavedStep)

def Method.scientificRevision : Method → Option String
  | .musclVanLeer | .wenoJS5 => some "3a158d7aef02de509cb762477904779f3478dac2"

private def hex (size : Nat) (s : String) : Bool :=
  s.utf8ByteSize == size && s.toList.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))

private def validateQualification (method : Method) (revision : String) (bytes : ByteArray)
    (digest : String) : Except String String := do
  let some source := String.fromUTF8? bytes | throw "invalid qualification record encoding"
  let record ← CaseFile.obj "$" (← Json.parse source)
    ["schema_version", "executable_sha256", "method", "checker_theorem", "scientific_revision", "target",
      "lean_toolchain", "compiler_sha256", "runtime_sha256", "compiler_flags"]
  let value := fun field => (record.req field).bind (CaseFile.str (record.at field))
  let version ← CaseFile.natAtLeast (record.at "schema_version") 0 (← record.req "schema_version")
  let flags : List String ← fromJson? (← record.req "compiler_flags")
  unless version == 1 && (← value "executable_sha256") == digest && (← value "method") == method.key &&
      (← value "checker_theorem") == method.checker && (← value "scientific_revision") == revision &&
      (← value "target") == "linux-x86_64-sse2-le" && (← value "lean_toolchain") == "leanprover/lean4:v4.36.0" &&
      hex 64 (← value "compiler_sha256") && hex 64 (← value "runtime_sha256") &&
      flags == ["-ffp-contract=off", "-fno-fast-math"] do
    throw "qualification metadata mismatch"
  return CaseFile.Sha256.hash bytes

private def runningExecutableSha256 : IO (Option String) := do
  try
    return some (CaseFile.Sha256.hash (← IO.FS.readBinFile "/proc/self/exe"))
  catch _ => return none

private def readQualification (method : Method) (revision digest : String) : IO (Option String) := do
  unless ← Fp2Native.environmentOK do return none
  try
    let base : System.FilePath := "/usr/share/cfdlean/ho-binary64-qualified"
    let dir := base / method.key
    let path := dir / (digest ++ ".json")
    unless (← base.symlinkMetadata).type == .dir && (← dir.symlinkMetadata).type == .dir do return none
    let info ← path.symlinkMetadata
    unless info.type == .file && info.byteSize <= 65536 do return none
    return (validateQualification method revision (← IO.FS.readBinFile path) digest).toOption
  catch _ => return none

private def eligible (p : Path) : Option (Method × Float × Float) :=
  match p.model, p.reconstruction, p.time, p.mesh with
  | .burgers, .muscl .vanLeer, .ssprk3, .uniform width => some (.musclVanLeer, width, 0)
  | .burgers, .wenoJS5 epsilon, .ssprk3, .uniform width => some (.wenoJS5, width, epsilon)
  | _, _, _, _ => none

private def readySummary (ctx : RecordContext) (qualified : Bool) (reason : Option String) : Json :=
  Json.mkObj [("family", toJson highOrderRequestKey), ("available", toJson qualified),
    ("native_qualified", toJson qualified), ("method", toJson (ctx.method.map Method.key)),
    ("checker_soundness", toJson (ctx.method.map Method.checker)), ("reason", toJson reason)]

structure Collector where
  capacity : Nat
  observe : SavedStep Float → IO Unit
  finish : Nat → IO (Json × Json)

private def unavailableCollector (ctx : RecordContext) (reason : String) : Collector :=
  ⟨0, fun _ => pure (), fun _ => pure (readySummary ctx false (some reason), unavailable ctx reason)⟩

private def rejectCollector (ctx : RecordContext) (reason : Reason) : Collector :=
  ⟨0, fun _ => pure (), fun _ => pure (readySummary ctx true none, refused ctx ⟨0, ⟨0, reason⟩⟩)⟩

private def boundedBudget (budget : ℚ) : Bool :=
  let limit : Nat := 1 <<< 4096
  budget.num.natAbs < limit && budget.den < limit

private def issue (ctx : RecordContext) (cfg : Parameters) (request : HighOrderRequest)
    (initial : Array Float) (steps : List (SavedStep Float)) : Except TraceFailure Json :=
  match cfg.method with
  | .musclVanLeer => issueMuscl ctx cfg request.maxSteps initial steps
  | .wenoJS5 => issueWeno ctx cfg request.maxSteps initial steps

def collectNative (p : Path) (guarantees : GuaranteeRequest) (request : HighOrderRequest)
    (caseSha256 : Option String) (cells : Nat) (planned : Option Nat)
    (initial : Unit → Array Float) : IO Collector := do
  let ctx : RecordContext := ⟨guarantees.digest, caseSha256, none, none, none, none, none, none⟩
  let some (method, width, epsilon) := eligible p | return unavailableCollector ctx "path-unavailable"
  let ctx := { ctx with method := some method, width := some width, regularization := some epsilon }
  let some revision := method.scientificRevision | return unavailableCollector ctx "native-qualification-unavailable"
  if caseSha256.isNone then return unavailableCollector ctx "case-provenance-unavailable"
  let some digest ← runningExecutableSha256 | return unavailableCollector ctx "native-qualification-unavailable"
  let ctx := { ctx with executableSha256 := some digest, scientificRevision := some revision }
  let some qualification ← readQualification method revision digest |
    return unavailableCollector ctx "native-qualification-unavailable"
  let ctx := {ctx with qualificationSha256 := some qualification}
  if request.precision != method.workingPrecision then return rejectCollector ctx (.interval .invalidParameters)
  if !boundedBudget request.widthBudget || !boundedBudget request.weightedBudget then
    return rejectCollector ctx (.interval .resourceLimit)
  if !(6 ≤ cells && cells ≤ 64 && 1 ≤ request.maxSteps && request.maxSteps ≤ 128) ||
      planned.any (· > request.maxSteps) then return rejectCollector ctx (.interval .resourceLimit)
  let .ok cfg := parameters method width epsilon ⟨request.widthBudget, request.weightedBudget⟩ |
    return rejectCollector ctx (.interval .invalidParameters)
  unless E1.SSPRK3.kernelCoefficientWords == E1.SSPRK3.coefficientWords do
    return rejectCollector ctx (.interval .wordBinding)
  let initial := initial ()
  if initial.size != cells then return rejectCollector ctx (.interval .shape)
  let stable ← IO.mkRef true
  let trace ← IO.mkRef (#[] : Array (SavedStep Float))
  return ⟨request.maxSteps, fun saved => do
    unless ← Fp2Native.environmentOK do stable.set false
    if saved.number ≤ request.maxSteps then trace.modify (·.push saved), fun count => do
    if !(← stable.get) || !(← Fp2Native.environmentOK) then
      return (readySummary ctx false (some "native-qualification-unavailable"),
        unavailable ctx "native-qualification-unavailable")
    let status := readySummary ctx true none
    if request.maxSteps < count then
      return (status, refused ctx ⟨request.maxSteps + 1, ⟨0, .interval .resourceLimit⟩⟩)
    let saved ← trace.get
    if count != saved.size then return (status, refused ctx ⟨0, ⟨0, .interval .shape⟩⟩)
    match issue ctx cfg request initial saved.toList with
    | .error failure => return (status, refused ctx failure)
    | .ok row => return (status, row)⟩

def appendResult (guarantees : Json) (extension : Json × Json) : Json :=
  let entries := ((guarantees.getObjVal? "qualified_methods").bind Json.getArr?).toOption.getD #[]
  let results := (guarantees.getObjVal? "results").toOption.getD (Json.mkObj [])
  (guarantees.setObjVal! "qualified_methods" (Json.arr (entries.push extension.1))).setObjVal!
    "results" (results.setObjVal! highOrderRequestKey extension.2)

end CFDLean.Exec.FV.Contracts.HighOrderBinary64
