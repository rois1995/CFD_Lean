import CaseFile
import CFDLean.Exec.E1.IntervalTrajectory

/-! Opt-in F6 options. The ordinary driver still receives the original numerical case fields. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open Lean System

inductive Strategy where
  | direct
  | weightedL1Shadow
  | directShadowExperiment
  | characteristicExperiment
  deriving DecidableEq, Repr

structure CaseSettings where
  dt : Float
  exactDt : ℚ
  steps : Nat
  segmentSteps : Nat
  initialPrecision : Nat
  strategy : Strategy
  shockBenchmark : Bool := false

def shockBenchmarkId : String := "euler1d-moving-shock-v1"

inductive Command where
  | capture (directory : FilePath) (resume : Option FilePath) (stopAfter : Option Nat)
  | verify (directory : FilePath)
  deriving Repr

private inductive Request where
  | capture (directory : FilePath)
  | verify (directory : FilePath)

private def operand (flag input : String) : Except String String :=
  if input.isEmpty || input.startsWith "--" then throw s!"{flag}: missing value" else pure input

/-- Extract only F6 flags and leave the remaining arguments in their original order. -/
def parseCommand (args : List String) : Except String (List String × Option Command) :=
  loop args [] none none none
where
  loop : List String → List String → Option Request → Option FilePath → Option Nat →
      Except String (List String × Option Command)
    | [], kept, some (.capture directory), resume, stopAfter =>
      .ok (kept.reverse, some (.capture directory resume stopAfter))
    | [], kept, some (.verify directory), none, none =>
      .ok (kept.reverse, some (.verify directory))
    | [], kept, none, none, none => .ok (kept.reverse, none)
    | [], _, _, _, _ => .error "resume and stop-after require --f6-capture"
    | "--f6-capture" :: path :: rest, kept, none, resume, stopAfter => do
      let value ← operand "--f6-capture" path
      loop rest kept (some (.capture value)) resume stopAfter
    | "--f6-verify" :: path :: rest, kept, none, resume, stopAfter => do
      let value ← operand "--f6-verify" path
      loop rest kept (some (.verify value)) resume stopAfter
    | "--f6-resume" :: path :: rest, kept, request, none, stopAfter => do
      let value ← operand "--f6-resume" path
      loop rest kept request (some value) stopAfter
    | "--f6-stop-after" :: stepText :: rest, kept, request, resume, none => do
      let some step := stepText.toNat? | throw "--f6-stop-after: expected a positive step number"
      unless step > 0 do throw "--f6-stop-after: expected a positive step number"
      loop rest kept request resume (some step)
    | first :: rest, kept, request, resume, stopAfter =>
      if ["--f6-capture", "--f6-verify", "--f6-resume", "--f6-stop-after"].contains first then
        .error s!"{first}: duplicate option or missing value"
      else loop rest (first :: kept) request resume stopAfter

def precisionLadder : CaseFile.Reconstruction → List Nat
  | .weno _ => [1024, 1536, 3072, 6144, 8192]
  | _ => [160, 320, 640, 1280, 2560, 5120, 8192]

private def fixedDt (value : String) : Except String (Float × ℚ) := do
  let [n, d] := value.splitOn "/" | throw "fixed-dt-invalid"
  let some numerator := n.toNat? | throw "fixed-dt-invalid"
  let some denominator := d.toNat? | throw "fixed-dt-invalid"
  unless numerator > 0 && denominator > 0 do throw "fixed-dt-invalid"
  let exact := Rat.divInt numerator denominator
  let dt := CaseFile.ofRatio numerator denominator
  unless E1.value dt == some exact do throw "fixed-dt-not-exact"
  return (dt, exact)

private def parseStrategy (value : String) : Except String Strategy :=
  match value with
  | "direct" => .ok .direct
  | "weighted-l1-shadow" => .ok .weightedL1Shadow
  | "direct-shadow-experiment" => .ok .directShadowExperiment
  | "characteristic-experiment" => .ok .characteristicExperiment
  | _ => .error "invalid-strategy"

/-- Use the case source for provenance and project only the F6 section out of
the JSON passed to the existing strict numerical decoder. -/
def decodeCaseSettings (source : Json) : Except String (CaseSettings × Json) := do
  let key := "segmented_certificate"
  let .obj entries := source | throw "invalid-case"
  let options ← CaseFile.obj ("$." ++ key) (← source.getObjVal? key)
    ["schema_version", "fixed_dt", "segment_steps", "initial_precision_bits", "strategy", "pde_benchmark"]
  let time ← CaseFile.obj "$.time" (← source.getObjVal? "time")
    ["integrator", "cfl", "cfl_max", "policy", "steps", "final_time"]
  if time.get? "policy" == some (.str "adaptive") then throw "adaptive-time-unsupported"
  unless time.get? "integrator" == some (.str "ssprk3") do throw "unsupported-integrator"
  let integer (o : CaseFile.Obj) (name : String) (lower : Nat) :=
    (o.req name).bind (CaseFile.natAtLeast (o.at name) lower)
  let version ← integer options "schema_version" 1
  unless version == 1 do throw "unsupported-f6-schema"
  let steps ← integer time "steps" 1
  unless time.get? "final_time" |>.isNone do throw "fixed-time-plan-unsupported"
  unless steps ≤ 10000 do throw "step-cap"
  let segmentSteps ← integer options "segment_steps" 1
  unless segmentSteps ≤ 128 do throw "segment-step-cap"
  let initialPrecision ← integer options "initial_precision_bits" 1
  let scheme ← CaseFile.decodeScheme (← source.getObjVal? "scheme")
  unless (precisionLadder scheme).contains initialPrecision do throw "invalid-initial-precision"
  let (dt, exact) ← fixedDt (← (options.req "fixed_dt").bind (CaseFile.str (options.at "fixed_dt")))
  let strategy ← parseStrategy (← (options.req "strategy").bind (CaseFile.str (options.at "strategy")))
  let shockBenchmark ← match options.get? "pde_benchmark" with
    | none => pure false
    | some (.str value) =>
      if value == shockBenchmarkId then pure true else throw "pde-benchmark-scope"
    | some _ => throw "pde-benchmark-scope"
  if shockBenchmark && !(exact == 1/1024 && steps == 8 && segmentSteps == 4 &&
      initialPrecision == 320 && strategy == .direct) then
    throw "pde-benchmark-scope"
  return (⟨dt, exact, steps, segmentSteps, initialPrecision, strategy, shockBenchmark⟩,
    Json.mkObj (entries.toList.filter (·.1 != key)))

end CFDLean.Exec.FV.Contracts.LongHorizon
