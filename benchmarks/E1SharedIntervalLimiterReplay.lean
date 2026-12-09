import CFDLean.Exec.E1.SharedIntervalLimiter
import CFDLean.Exec.E1.Limiter
import Lean.Data.Json

open CFDLean.Exec CFDLean.Exec.E1 CFDLean.Exec.E1.Interval Lean
open CFDLean.Exec.FV1D (TimeIntegrator burgersStep)
open scoped CFDLean.Exec.E1 CFDLean.Exec.E1.E1M

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def compareCheckers (L : Limiter) (method : TimeIntegrator) (count : Nat) (limits : Limits)
    (dx : Float) (initial : Array Float) (steps : Array Step) :
    IO (Except Rejection (List Summary)) := do
  let shared := checkSharedMuscl L method count limits dx initial steps
  let legacy := checkMuscl L method count limits dx initial steps
  let agrees := match shared, legacy with
    | .ok a, .ok b => a == b
    | .error a, .error b => a.reason == b.reason && a.step == b.step
    | _, _ => false
  require agrees "shared and legacy interval limiter checkers disagree"
  return shared

private def checked {α : Type} (result : Except Rejection α) : IO α :=
  match result with
  | .ok value => pure value
  | .error e => throw (IO.userError s!"unexpected rejection: {repr e}")

private def rejected (result : Except Rejection (List Summary)) (reason : Failure) (index : Nat) :
    IO Unit := do
  let .error e := result | throw (IO.userError s!"expected rejection at prefix {index}")
  require (e.reason == reason && e.step == index) s!"unexpected rejection: {repr e}"
  IO.println s!"rejection reason={repr e.reason} step={e.step}"

private def observe (L : Limiter) (method : TimeIntegrator) (dx : Float) (initial : Array Float)
    (timesteps : Array Float) : IO (Array Step) := do
  let mut old := initial
  let mut observed := #[]
  for dt in timesteps do
    let next := sharedMusclStep L method dx dt old
    require (next.map Float.toBits == (burgersStep (.muscl L) method (.uniform dx) dt old).map Float.toBits)
      "shared and legacy limiter words disagree"
    observed := observed.push ⟨dt, next⟩
    old := next
  return observed

private def stateValues (state : Array Float) : IO (Array ℚ) :=
  match state.mapM value with
  | some qs => pure qs
  | none => throw (IO.userError "unexpected nonfinite replay state")

private def boxes (state : Array ℚ) : IO (Array Interval.Dyadic) :=
  match state.mapM Interval.singleton with
  | .ok box => pure box
  | .error e => throw (IO.userError s!"unexpected singleton failure: {repr e}")

private def limits : Limits := ⟨1/2^56, 1/2^44⟩
private def signed : Array Float := #[-2, -1, 1, 4, 0, -1.5]

private def exactReplay (L : Limiter) (method : TimeIntegrator) (dx : Float) (initial : Array Float)
    (observed : Array Step) (exactPrefixes : Nat) : IO (List Summary) := do
  let some h := value dx | throw (IO.userError "nonfinite fixture width")
  let summaries ← checked (← compareCheckers L method observed.size limits dx initial observed)
  require (summaries.length == observed.size + 1) "missing reported prefix"
  let adapter := sharedMusclAdapter L method dx h
  let mut q ← stateValues initial
  let mut box ← boxes q
  for k in [:observed.size] do
    let s := observed[k]!
    let some dt := value s.dt | throw (IO.userError "nonfinite fixture timestep")
    let .ok next := adapter.enclose dt box | throw (IO.userError "exact replay enclosure rejected")
    let words ← stateValues s.output
    require (words.size == next.size) "replay output shape"
    if k < exactPrefixes then
      q := burgersStep (.muscl L) method (.uniform h) dt q
      require (q.size == next.size) "exact state shape"
    let mut width : ℚ := 0
    let mut bound : ℚ := 0
    for i in [:next.size] do
      let some d := next[i]? | throw (IO.userError "missing replay cell")
      let cell := cellBound words[i]! d
      if k < exactPrefixes then
        require (decide (d.lo ≤ q[i]! ∧ q[i]! ≤ d.hi ∧ |words[i]! - q[i]!| ≤ cell))
          "exact value outside the certified interval"
      width := max width (d.hi-d.lo)
      bound := max bound cell
    require (summaries[k+1]? == some ⟨width, bound⟩) "checker summary differs from replay"
    box := next
  return summaries

private def guardProducts (u : Array ℚ) : Array ℚ :=
  Array.ofFn fun i : Fin u.size => (u[i] - u[prevIdx i]) * (u[nextIdx i] - u[i])

private def methodName : TimeIntegrator → String
  | .forwardEuler => "fe"
  | .ssprk2 => "ssprk2"
  | .ssprk3 => "ssprk3"

private def fraction (b : Rat) : String := s!"{b.num}/{b.den}"

private def summaryJson (summary : Summary) : Json :=
  Json.mkObj [("width", toJson (fraction summary.width)), ("bound", toJson (fraction summary.error))]

private def controls : IO Unit := do
  let signedDt : Array Float := #[0.0625, 0.03125]
  for L in #[Limiter.none, .minmod, .mc, .superbee, .vanLeer, .vanAlbada] do
    for method in #[TimeIntegrator.forwardEuler, .ssprk2, .ssprk3] do
      let observed ← observe L method 3 signed signedDt
      let reduced := L == .vanAlbada && methodName method == "ssprk3"
      let summaries ← exactReplay L method 3 signed observed (if reduced then 1 else 2)
      if reduced then
        let reducedTrace ← observe L method 3 #[-2, 1] signedDt
        discard (exactReplay L method 3 #[-2, 1] reducedTrace 2)
      IO.println (Json.mkObj [("limiter", toJson (((reprStr L).splitOn ".").getLast!)),
        ("method", toJson (methodName method)), ("summaries", toJson (summaries.map summaryJson)), ("words", toJson (observed.map fun s =>
            s.output.map (fun x => toString x.toBits.toNat)))]).compress
  let plateau : Array Float := #[0.3, 0.3, 0.3, 0.3, 0.3, 0.7]
  let plateauDt : Array Float := #[0.25, 0.25, 0.25]
  for L in #[Limiter.none, .minmod, .mc, .superbee] do
    discard (exactReplay L .forwardEuler 3 plateau (← observe L .forwardEuler 3 plateau plateauDt) 3)
  for L in #[Limiter.vanLeer, .vanAlbada] do
    rejected (← compareCheckers L .forwardEuler 3 limits 3 plateau
      (← observe L .forwardEuler 3 plateau plateauDt)) .undecidedSign 2
    let dx : Float := 1/6
    let timeline := Array.replicate 3 (0.125*dx/0.7)
    rejected (← compareCheckers L .forwardEuler 3 limits dx plateau
      (← observe L .forwardEuler dx plateau timeline)) .undecidedSign 2
    let constant := #[0.5, 0.5, 0.5]
    let zero ← checked (← compareCheckers L .forwardEuler 2 ⟨0, 0⟩ 1 constant
      (← observe L .forwardEuler 1 constant #[0.125, 0.125]))
    require (zero == [⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩]) "constant zero-guard reports differ"
    let transition : Array Float := #[-0.625, -0.6875, 0.9375, 0.625, -0.9375]
    let q ← stateValues transition
    let before := guardProducts q
    let after := guardProducts (limiterEulerStepArray L (1 : ℚ) (1/8) q)
    for i in [:2] do
      require (decide (before[i]! < 0 ∧ 0 < after[i]!)) "guard transition disappeared"
    discard (exactReplay L .forwardEuler 1 transition (← observe L .forwardEuler 1 transition #[0.125, 0.125]) 2)
    let h := Float.ofBits 0x1e30000000000000
    let some hq := value h | throw (IO.userError "underflow fixture is nonfinite")
    require (hq == 1/2^540 && limiterSlope L h h == 0 && limiterSlope L hq hq == hq)
      "native underflow fixture no longer changes the sign test"
    let tiny := #[0, h, 2*h, 0]
    rejected (← compareCheckers L .forwardEuler 1 limits h tiny (← observe L .forwardEuler h tiny #[0.0625]))
      .undecidedSign 1
  let observed ← observe .minmod .forwardEuler 3 signed signedDt
  let second := observed[1]!
  let tampered := { second with output := second.output.set! 0 (-second.output[0]!) }
  rejected (← compareCheckers .minmod .forwardEuler 2 limits 3 signed #[observed[0]!, tampered]) .wordBinding 2
  let u := (← boxes #[-2, 1]).map (fun d => Eval.mk (p := 80) (.ok d))
  let dt : Eval 80 := ⟨singleton (1/8)⟩
  match (sharedAuditedStep .vanAlbada .forwardEuler 0 dt u).bind collect with
  | .error .undefinedDivision => IO.println "audited zero width reports undefined division"
  | _ => throw (IO.userError "audited stage did not report its zero-containing width divisor")
  IO.println "E1I-M compiled trajectory controls passed"

private def measureCosts : IO Unit := do
  let n := 4096
  let count := 64
  let initial := Array.ofFn fun i : Fin n => 1 + (i.val % 64).toFloat / 128
  let dx : Float := 1/n.toFloat
  let dt : Float := 1/268435456
  let observed ← observe .vanAlbada .ssprk3 dx initial (Array.replicate count dt)
  let start ← IO.monoNanosNow
  let outcome := checkSharedMuscl .vanAlbada .ssprk3 count ⟨1/2^40, 1/2^40⟩ dx initial observed
  let elapsed := (← IO.monoNanosNow) - start
  let label := s!"vanalbada ssprk3 N={n} steps={count} p={musclPrecision} checker_ns={elapsed}"
  match outcome with
  | .ok reports =>
    let width := reports.foldl (fun w s => max w s.width) 0
    let bound := reports.foldl (fun b s => max b s.error) 0
    let some first := reports[1]? | throw (IO.userError "missing first measurement")
    IO.println s!"{label} status=accepted first_width={first.width} max_width={width} max_bound={bound}"
  | .error e => IO.println s!"{label} status=rejected reason={repr e.reason} prefix={e.step}"

private structure WordsStep where
  dt : Nat
  output : Array Nat
  deriving FromJson

private structure DriverTrace where
  limiter : String
  method : String
  dx : Nat
  initial : Array Nat
  count : Nat
  widthBudget : Int × Nat
  errorBudget : Int × Nat
  steps : Array WordsStep
  deriving FromJson

private def decodeWord (word : Nat) : IO Float := do
  require (word < 2^64) "recorded word exceeds binary64 width"
  return Float.ofBits word.toUInt64

private def decodeBudget (parts : Int × Nat) : IO Rat := do
  require (parts.2 != 0) "recorded budget has a zero denominator"
  return (parts.1 : Rat) / (parts.2 : Rat)

private def replayDriver (path : String) : IO Unit := do
  let text ← IO.FS.readFile path
  let input : DriverTrace ← IO.ofExcept (Json.parse text >>= fromJson?)
  let some L := ([("none", Limiter.none), ("minmod", .minmod), ("mc", .mc), ("superbee", .superbee),
    ("vanLeer", .vanLeer), ("vanAlbada", .vanAlbada)] : List (String × Limiter)).lookup input.limiter
    | throw (IO.userError "invalid recorded limiter")
  let some method := ([("fe", TimeIntegrator.forwardEuler), ("ssprk2", .ssprk2), ("ssprk3", .ssprk3)]
    : List (String × TimeIntegrator)).lookup input.method
    | throw (IO.userError "invalid recorded time integrator")
  let initial ← input.initial.mapM decodeWord
  let dx ← decodeWord input.dx
  let steps ← input.steps.mapM fun step => do
    return (⟨← decodeWord step.dt, ← step.output.mapM decodeWord⟩ : Step)
  let limits := ⟨← decodeBudget input.widthBudget, ← decodeBudget input.errorBudget⟩
  let result ← compareCheckers L method input.count limits dx initial steps
  let data := match result with
    | .ok summaries => Json.mkObj [("status", toJson "accepted"), ("summaries", toJson (summaries.map summaryJson))]
    | .error e => Json.mkObj [("status", toJson "rejected"),
        ("reason", toJson (((reprStr e.reason).splitOn ".").getLast!)), ("step", toJson e.step)]
  IO.println data.compress

def main (args : List String) : IO Unit := do
  match args with
  | [] => controls
  | ["--measure"] =>
    controls
    measureCosts
  | [path] => replayDriver path
  | _ => throw (IO.userError "usage: e1SharedIntervalLimiterReplay [--measure | driver-trace.json]")
