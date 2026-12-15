import CFDLean.Exec.FV.Contracts.Multidimensional.BurgersRecord
import CaseFile.Sha256

/-! Read and bind the actual captured word record to a fresh native replay. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional.NativeReplay

open Lean CFDLean.Exec.E1.Interval

def field (value : Json) (name : String) : Except String Json :=
  value.getObjVal? name

def rawWord (json : Json) : Except String Float := do
  let text ← json.getStr?
  let some bits := text.toNat? | throw "bad-word"
  if bits ≥ 2^64 || toString bits != text then throw "bad-word"
  return Float.ofBits (UInt64.ofNat bits)

def nativeRow (components : Nat) (json : Json) : Except String (Array Float) := do
  let cells ← (← json.getArr?).mapM fun cell => do
    let row ← cell.getArr?
    if row.size != components then throw "scope-mismatch"
    row.mapM rawWord
  return cells.flatMap id

def fitSize {α : Type} (size : Nat) (values : Array α) : Except String (_root_.Vector α size) :=
  if h : values.size = size then .ok ⟨values, h⟩ else .error "shape"

def decodeStep (components size : Nat) (row : Json) : Except String ObservedStep := do
  let dt ← rawWord (← field row "dt_word")
  let slots ← (← (← field row "slots").getArr?).mapM (nativeRow components)
  unless slots.all (fun slot => slot.size == size * components) do throw "shape"
  let visits ← (← (← field row "fe_visits").getArr?).mapM (fun visit => field visit "spatial_branches")
  return ⟨dt, ← fitSize 6 slots, ← fitSize 3 visits⟩

def refusalCode : Refusal → String
  | .interval .nonfinite => "nonfinite-word"
  | .interval .widthBudget | .interval .errorBudget | .componentBudget => "budget-exceeded"
  | .cfl => "cfl"
  | .branchMismatch => "branch-mismatch"
  | .unsupportedRoute => "scope-mismatch"
  | .geometry => "geometry"
  | .ambiguousAdmissibility => "ambiguous-admissibility"
  | .densityMargin => "density-margin"
  | .pressureMargin => "pressure-margin"
  | .unfinishedTrace => "incomplete-run"
  | .nativeProvenance => "unqualified-executable"
  | .interval reason => toString (repr reason)

def retryable : Refusal → Bool
  | .interval .widthBudget | .interval .undecidedSign | .interval .undefinedDivision => true
  | .ambiguousAdmissibility => true
  | _ => false

def floatValue (native : Float) : Except String ℚ :=
  (decode native).mapError fun _ => "nonfinite-word"

def slotJson (bound : SlotBounds) : Json :=
  Json.mkObj [("maximum_width", toJson (toString bound.width)),
    ("weighted_l1_upper_bound", toJson (toString bound.weightedL1)),
    ("maximum_component_error", toJson (toString bound.componentError))]

/-- Use a stable MD64 reason for the ordinary schema's zero epsilon rejection. -/
def caseRefusal (reason : String) : String :=
  if reason == "$.scheme.weno_epsilon: must be greater than zero" then "invalid-regularization" else reason

def sameTrace (geometry : List String) (candidate reference : Json) : Except String Unit := do
  unless (← field candidate "executable_sha256") == (← field reference "executable_sha256") do
    throw "unqualified-executable"
  for name in ["driver", "model", "flux", "reconstruction", "limiter", "guard", "prepared", "components",
      "n", "case_sha256", "integrator"] ++ geometry do
    unless (← field candidate name) == (← field reference name) do throw "scope-mismatch"
  let observed ← (← field candidate "steps").getArr?
  let expected ← (← field reference "steps").getArr?
  unless observed.size == expected.size do throw "incomplete-run"
  for i in [:expected.size] do
    let obs ← (← field observed[i]! "slots").getArr?
    let ref ← (← field expected[i]! "slots").getArr?
    unless obs.size == ref.size do throw "shape"
    for j in [:ref.size] do
      unless obs[j]! == ref[j]! do throw s!"stage-word-mismatch prefix {i + 1} slot {j}"
  unless candidate == reference do throw "trace-word-mismatch"

def readJson (path : System.FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

def withReplay (solver casePath tracePath : System.FilePath)
    (geometry : List String) (negative : List System.FilePath) (check : Json → Except String Json) : IO Json := do
  let trace ← readJson tracePath
  let executable ← CaseFile.Sha256.hash <$> IO.FS.readBinFile solver
  unless (← IO.ofExcept (field trace "executable_sha256")) == toJson executable do
    throw (IO.userError "unqualified-executable")
  let caseDigest ← CaseFile.Sha256.hash <$> IO.FS.readBinFile casePath
  unless (← IO.ofExcept (field trace "case_sha256")) == toJson caseDigest do
    throw (IO.userError "scope-mismatch")
  IO.FS.withTempFile fun _ replayPath => do
    let replayStart ← IO.monoMsNow
    let process ← IO.Process.output {
      cmd := solver.toString
      args := #["--case", casePath.toString, "--md64-trace", replayPath.toString] }
    unless process.exitCode == 0 do throw (IO.userError s!"native-replay: {process.stderr.trimAscii}")
    let nativeMs := (← IO.monoMsNow) - replayStart
    let reference ← readJson replayPath
    IO.ofExcept (sameTrace geometry trace reference)
    let checkStart ← IO.monoMsNow
    let result ← IO.ofExcept (check trace)
    let checkerMs := (← IO.monoMsNow) - checkStart
    let refusals ← negative.mapM fun path => do
      let altered ← readJson path
      let reason ← match sameTrace geometry altered reference with
        | .error reason => pure reason
        | .ok _ => throw (IO.userError s!"negative trace {path} was accepted")
      return Json.mkObj [("trace", toJson path.toString), ("status", toJson "refused"), ("reason", toJson reason)]
    let digest := CaseFile.Sha256.hash (← IO.FS.readBinFile tracePath)
    return (((result.setObjVal! "trace_sha256" (toJson digest)).setObjVal!
      "native_replay_milliseconds" (toJson nativeMs)).setObjVal! "dyadic_checker_milliseconds"
        (toJson checkerMs)).setObjVal! "negative_controls" (toJson refusals)

end CFDLean.Exec.FV.Contracts.Multidimensional.NativeReplay
