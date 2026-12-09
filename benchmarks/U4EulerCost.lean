import CFDLean.Exec.E1.EulerIntervalTrajectory
import Lean.Data.Json

open Lean CFDLean.Exec CFDLean.Exec.E1 CFDLean.Exec.E1.Interval CFDLean.Exec.FV1D

private structure WordsStep where
  dt : Nat
  output : Array Nat
  deriving FromJson

private structure Trace where
  method : String
  dx : Nat
  gamma : Nat
  cfl : Nat
  cflMax : Nat
  initial : Array Nat
  count : Nat
  widthBudget : Int × Nat
  errorBudget : Int × Nat
  steps : Array WordsStep
  deriving FromJson

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def checked {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error e => throw (IO.userError (reprStr e))

private def word (n : Nat) : IO Float := do
  require (n < 2^64) "invalid binary64 word"
  return Float.ofBits n.toUInt64

private def budget (parts : Int × Nat) : IO Rat := do
  require (parts.2 != 0) "zero budget denominator"
  return (parts.1 : Rat) / parts.2

private def exact (x : Float) : IO Rat :=
  (value x).getDM (throw (IO.userError "non-finite Euler input"))

private def input80 (x : Float) : IO (Eval 80) := do
  return ⟨.ok (← checked (singleton (← exact x)))⟩

@[noinline] private def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let result := f ()
  return (result, (← IO.monoNanosNow) - start)

private def measurePair {α : Type} (label phase : String) (observe : α → IO Json)
    (legacy shared : Unit → α) : IO Json := do
  let reference ← observe (legacy ())
  require ((← observe (shared ())) == reference) s!"{label} {phase}: warm-up differs"
  let mut samples := #[]
  for sharedFirst in [false, true] do
    let (a, b) ← if sharedFirst then do
      let b ← timed shared
      let a ← timed legacy
      pure (a, b)
    else do
      let a ← timed legacy
      let b ← timed shared
      pure (a, b)
    require ((← observe a.1) == reference && (← observe b.1) == reference)
      s!"{label} {phase}: timed outputs differ"
    samples := samples.push (a.2, b.2)
  return Json.mkObj [("phase", toJson phase), ("samples_ns", toJson samples), ("result", reference)]

private def observeChecker : Except Rejection (List Summary) → IO Json
  | .error e => pure (Json.mkObj [("status", toJson "rejected"),
      ("reason", toJson ((reprStr e.reason).splitOn ".").getLast!), ("step", toJson e.step)])
  | .ok values => pure (Json.mkObj [("status", toJson "accepted"), ("summaries", toJson (values.map fun r =>
      Json.mkObj [("width", toJson (toString r.width)), ("bound", toJson (toString r.error))]))])

-- Benchmark access keeps the setup and exact summary operations out of the public API.
macro "profilePrivate%" source:ident name:ident : term =>
  pure (mkIdent (mkPrivateNameCore source.getId name.getId))

private structure PrefixTimes where
  stepIndex : Nat
  decodeNs : Nat
  nativeNs : Option Nat := none
  wordCheckNs : Option Nat := none
  encloseNs : Option Nat := none
  summaryNs : Option Nat := none
  deriving ToJson

private def profileStep (a : Adapter) (limits : Limits) (stepIndex : Nat) (old : Array Float)
    (box : Array Interval.Dyadic) (step : Step) :
    IO (Except Failure (Array Interval.Dyadic × Summary) × PrefixTimes) := do
  let (decoded, elapsed) ← timed (α := Except Failure (Rat × Array Rat)) fun _ => do
    let t ← decode step.dt
    unless 0 ≤ t do throw .invalidParameters
    if step.output.size ≠ old.size then throw .shape
    let words ← step.output.mapM decode
    pure (t, words)
  let times : PrefixTimes := { stepIndex := stepIndex, decodeNs := elapsed }
  match decoded with
  | .error e => return (.error e, times)
  | .ok (t, words) =>
    let (native, elapsed) ← timed fun _ => a.native step.dt old
    let times := { times with nativeNs := some elapsed }
    let (wordsMatch, elapsed) ← timed fun _ => step.output.map Float.toBits == native.map Float.toBits
    let times := { times with wordCheckNs := some elapsed }
    unless wordsMatch do return (.error .wordBinding, times)
    let (enclosed, elapsed) ← timed fun _ => a.enclose t box
    let times := { times with encloseNs := some elapsed }
    match enclosed with
    | .error e => return (.error e, times)
    | .ok next =>
      let (report, elapsed) ← timed (α := Except Failure Summary) fun _ => do
        if next.size ≠ words.size then throw .shape
        let summarize := profilePrivate% CFDLean.Exec.E1.IntervalTrajectory CFDLean.Exec.E1.Interval.summarize
        let report := summarize words next
        unless report.width ≤ limits.width do throw .widthBudget
        unless report.error ≤ limits.error do throw .errorBudget
        pure report
      return (report.map (next, ·), { times with summaryNs := some elapsed })

private def profileTrace (label : String) (adapter : Method → EulerParameters Float →
    EulerParameters Rat → Adapter) (method : Method) (limits : Limits) (params : EulerParameters Float)
    (initial : Array Float) (steps : Array Step) (expected : Json) : IO Json := do
  -- The complete checker has already validated the fixture's count, capacity, and budgets.
  let start ← IO.monoNanosNow
  let setup := profilePrivate% CFDLean.Exec.E1.EulerIntervalTrajectory CFDLean.Exec.E1.Interval.eulerSetup
  let exact ← checked (setup method params initial.size)
  let a := adapter method params exact
  let mut box ← checked (initial.mapM fun word => decode word >>= singleton)
  let setupNs := (← IO.monoNanosNow) - start
  let mut prefixes := #[]
  let mut old := initial
  let mut summaries := [⟨0, 0⟩]
  let mut rejected := none
  for i in [:steps.size] do
    let step := steps[i]!
    let (result, times) ← profileStep a limits (i + 1) old box step
    prefixes := prefixes.push times
    match result with
    | .error e =>
      rejected := some (Rejection.mk e (i + 1))
      break
    | .ok (next, summary) =>
      box := next
      old := step.output
      summaries := summary :: summaries
  let (result, materializeNs) ← timed fun _ =>
    match rejected with
    | some e => Except.error e
    | none => Except.ok summaries.reverse
  require ((← observeChecker result) == expected) s!"{label}: profiled checker result differs"
  return Json.mkObj [("setup_ns", toJson setupNs), ("prefixes", toJson prefixes),
    ("materialize_ns", toJson materializeNs), ("result", expected)]

private def intervalValues (result : Except Failure (Array (EulerState (Eval 80)))) :
    Except Failure (Array Interval.Dyadic) :=
  result >>= fun cells => collect (packEuler cells)

private def observeInterval (result : Except Failure (Array Interval.Dyadic)) : IO Json := do
  let bounds ← checked result
  return toJson (bounds.map fun d => (toString d.lo, toString d.hi))

private def floatWords (output : Array (EulerState Float)) : Array Nat :=
  (packEuler output).map fun x => x.toBits.toNat

private def measureCase (profile : Bool) (whole : Option Bool)
    (archive : Json) (label : String) : IO Unit := do
  let row ← IO.ofExcept (archive.getObjVal? label)
  let t : Trace ← IO.ofExcept (fromJson? (← IO.ofExcept (row.getObjVal? "trace")))
  let method ← match t.method with
    | "fe" => pure Method.forwardEuler
    | "ssprk3" => pure Method.ssprk3
    | _ => throw (IO.userError "unrecognized Euler method")
  let params : EulerParameters Float := ⟨← word t.dx, ← word t.gamma, ← word t.cfl, ← word t.cflMax⟩
  let initial ← t.initial.mapM word
  let limits : Limits := ⟨← budget t.widthBudget, ← budget t.errorBudget⟩
  let steps : Array Step ← t.steps.mapM fun step => do
    return ⟨← word step.dt, ← step.output.mapM word⟩
  if let some shared := whole then
    let checker := if shared then checkSharedEuler else checkEuler
    let run := fun _ => checker method t.count limits params initial steps
    let expected ← IO.ofExcept (row.getObjVal? "result")
    require ((← observeChecker (run ())) == expected) s!"{label}: warm-up result differs"
    let (result, elapsed) ← timed run
    require ((← observeChecker result) == expected) s!"{label}: timed result differs"
    IO.println (Json.mkObj [("case", toJson label), ("ns", toJson elapsed), ("result", expected)]).compress
    return
  let some first := steps[0]? | throw (IO.userError "missing Euler step")
  let state := unpackEuler initial
  let floatResult ← measurePair label "float_step" (fun words => pure (toJson words))
    (fun _ => floatWords (eulerStep .firstOrder method.eulerIntegrator (.uniform params.dx)
      params.gamma Float.sqrt (fun _ => true) first.dt state))
    (fun _ => floatWords (sharedEulerStep method params.dx params.gamma Float.sqrt first.dt state))
  let expectedWords := toJson (first.output.map fun x => x.toBits.toNat)
  require ((← IO.ofExcept (floatResult.getObjVal? "result")) == expectedWords)
    s!"{label}: Float results differ from the accepted trace"
  let dx ← input80 params.dx
  let gamma ← input80 params.gamma
  let dt ← input80 first.dt
  let cells := unpackEuler (← initial.mapM input80)
  let stageResult ← measurePair label "audited_eval80_fe_stage" observeInterval
    (fun _ => intervalValues (eulerStage dx gamma dt cells))
    (fun _ => intervalValues (sharedEulerStage dx gamma dt cells))
  let intervalResult ← measurePair label "audited_eval80_step" observeInterval
    (fun _ => intervalValues (auditedEulerStep method dx gamma dt cells))
    (fun _ => intervalValues (sharedAuditedEulerStep method dx gamma dt cells))
  let audit := fun () => cells.mapM (auditEulerState gamma)
  let _ ← checked (audit ())
  let auditTimes ← [(), ()].mapM fun _ => do
    let (result, elapsed) ← timed audit
    let _ ← checked result
    pure elapsed
  let checkResult ← measurePair label "checker" observeChecker
    (fun _ => checkEuler method t.count limits params initial steps)
    (fun _ => checkSharedEuler method t.count limits params initial steps)
  require ((← IO.ofExcept (checkResult.getObjVal? "result")) ==
    (← IO.ofExcept (row.getObjVal? "result"))) s!"{label}: checker differs from the accepted result"
  let details ← if profile then do
    let expected ← IO.ofExcept (checkResult.getObjVal? "result")
    let legacy ← profileTrace label eulerAdapter method limits params initial steps expected
    let shared ← profileTrace label sharedEulerAdapter method limits params initial steps expected
    pure [("legacy_profile", legacy), ("shared_profile", shared)]
  else pure []
  IO.println (Json.mkObj ([("case", toJson label), ("audit_first_input_ns", toJson auditTimes),
    ("phases", toJson #[floatResult, stageResult, intervalResult, checkResult])] ++ details)).compress

def main (args : List String) : IO Unit := do
  let (profile, whole, args) := match args with
    | "--profile" :: rest => (true, none, rest)
    | "--whole-legacy" :: rest => (false, some false, rest)
    | "--whole-shared" :: rest => (false, some true, rest)
    | _ => (false, none, args)
  let path :: cases := args | throw (IO.userError
    "usage: U4EulerCost [--profile|--whole-legacy|--whole-shared] ARCHIVE CASE...")
  require (!cases.isEmpty) "at least one Euler case is required"
  let archive ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let shared ← IO.ofExcept (archive.getObjVal? "shared")
  let traces ← IO.ofExcept (shared.getObjVal? "traces")
  for label in cases do
    measureCase profile whole traces label
