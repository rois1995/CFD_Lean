import CFDLean.Exec.FV.Contracts.GuaranteeRequest
import Fp2Native

namespace CFDLean.Exec.FV.Contracts.Certification

open Lean

private def reasonCode : APriori.Failure → String
  | .resourceLimit => "resource-limit"
  | .invalidParameters => "invalid-parameters"
  | .emptyRun => "empty-run"
  | .shape => "shape"
  | .nonfinite => "nonfinite"
  | .width => "invalid-width"
  | .envelope => "envelope"
  | .overflow => "overflow"
  | .cfl => "cfl"
  | .retention => "retention"
  | .wordBinding => "word-binding"
  | .timestep => "timestep-cap"
  | .errorBudget => "error-budget"
  | .stepExcess => "step-excess"

private def rejection (failure : APriori.Rejection) : Json :=
  Json.mkObj [("status", "rejected"), ("reason", toJson (reasonCode failure.reason)),
    ("first_rejection", toJson failure.atStep), ("prefixes", Json.arr #[])]

private def unavailable (reason : String) : Json :=
  Json.mkObj [("status", "unavailable"), ("reason", toJson reason), ("prefixes", Json.arr #[])]

private def hex (size : Nat) (s : String) : Bool :=
  s.utf8ByteSize == size && s.toList.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))

-- The system release package installs this digest-addressed directory under its trusted, administrator-owned prefix.
private def qualificationDir : System.FilePath := "/usr/share/cfdlean/fp2-qualified"

private def validateQualification (bytes : ByteArray) (digest : String) : Except String String := do
  let some source := String.fromUTF8? bytes | throw "invalid qualification record encoding"
  let j ← Json.parse source
  let record ← CaseFile.obj "$" j ["schema_version", "executable_sha256", "scientific_revision",
    "target", "lean_toolchain", "compiler_sha256", "runtime_sha256", "compiler_flags"]
  let value := fun field => (record.req field).bind (CaseFile.str (record.at field))
  let version ← CaseFile.natAtLeast (record.at "schema_version") 0 (← record.req "schema_version")
  unless version == 1 && (← value "executable_sha256") == digest &&
      (← value "target") == "linux-x86_64-sse2-le" && (← value "lean_toolchain") == "leanprover/lean4:v4.36.0" &&
      hex 40 (← value "scientific_revision") && hex 64 (← value "compiler_sha256") &&
      hex 64 (← value "runtime_sha256") do
    throw "qualification metadata mismatch"
  let flags : List String ← fromJson? (← record.req "compiler_flags")
  unless flags == ["-ffp-contract=off", "-fno-fast-math"] do
    throw "qualification has incompatible C compiler flags"
  return CaseFile.Sha256.hash bytes

private def readQualification : IO (Option String) := do
  unless ← Fp2Native.environmentOK do return none
  try
    let digest := CaseFile.Sha256.hash (← IO.FS.readBinFile "/proc/self/exe")
    let record ← IO.FS.readBinFile (qualificationDir / (digest ++ ".json"))
    return (validateQualification record digest).toOption
  catch _ => return none

structure APrioriCollector where
  capacity : Nat
  sample : IO Unit
  finish : Nat → Array (FV1DDriver.SavedStep Float) → IO (Json × Json)

private def summary (structural qualified : Bool) (reason : Option String) : Json :=
  Json.mkObj [("family", "a-priori"), ("available", toJson (structural && qualified)),
    ("structural_eligibility", toJson structural), ("native_qualified", toJson qualified),
    ("reason", toJson reason),
    ("checker_soundness", "CFDLeanFP.BurgersFE.manifest_sound")]

private def eligibleWidth (p : Path) : Option Float :=
  match p.model, p.reconstruction, p.time, p.mesh with
  | .burgers, .firstOrder, .forwardEuler, .uniform width => some width
  | _, _, _, _ => none

def collectPrior (p : Path) (selection : APrioriSelection) (cells : Nat) (planned : Option Nat)
    (initial : Unit → Array Float) : IO APrioriCollector := do
  if let .probe := selection then
    let row := Json.mkObj [("family", "a-priori"), ("available", false),
      ("reason", "quantitative-trajectory-bound-unavailable"), ("status", "unavailable")]
    return ⟨0, pure (), fun _ _ => pure (row, row)⟩
  let some width := eligibleWidth p | return ⟨0, pure (), fun _ _ =>
    pure (summary false false (some "path-unavailable"), unavailable "path-unavailable")⟩
  let some qualification ← readQualification | return ⟨0, pure (), fun _ _ =>
    pure (summary true false (some "native-qualification-unavailable"), unavailable "native-qualification-unavailable")⟩
  let stable ← IO.mkRef true
  let sample := do
    unless ← Fp2Native.environmentOK do stable.set false
  let (cap, checked) := match selection with
    | .probe => (0, fun (_ : Nat) (_ : Array (FV1DDriver.SavedStep Float)) => unavailable "quantitative-trajectory-bound-unavailable")
    | .invalidShape => (0, fun _ _ => rejection ⟨.invalidParameters, 0⟩)
    | .fields cap parameters =>
      let prepared := do
        let req ← parameters.mapError fun reason =>
          if cells > 4096 || cap.any (fun k => cells*k > 1048576 ||
              (0 < k && planned.any (· > k))) then APriori.Failure.resourceLimit else reason
        let checked ← APriori.prepare req cells planned width (initial ())
        return (req.maxSteps, fun count saved => APriori.issuePrepared checked count saved qualification)
      match prepared with
      | .error reason => (0, fun _ _ => rejection ⟨reason, 0⟩)
      | .ok (limit, issue) => (limit, fun count saved =>
        match issue count saved.toList with
        | .error failure => rejection failure
        | .ok row => row)
  return ⟨cap, sample, fun count saved => do
    sample
    if ← stable.get then return (summary true true none, checked count saved)
    return (summary true false (some "native-qualification-unavailable"), unavailable "native-qualification-unavailable")⟩

end CFDLean.Exec.FV.Contracts.Certification
