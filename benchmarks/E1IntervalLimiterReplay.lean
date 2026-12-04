import CFDLean.Exec.E1.IntervalLimiter
import CFDLean.Exec.E1.Limiter
import Lean.Data.Json

open CFDLean.Exec CFDLean.Exec.E1 CFDLean.Exec.E1.Interval Lean
open CFDLean.Exec.FV1D (TimeIntegrator burgersStep)
open scoped CFDLean.Exec.E1 CFDLean.Exec.E1.E1M

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def checked {α : Type} (result : Except Rejection α) : IO α :=
  match result with
  | .ok value => pure value
  | .error e => throw (IO.userError s!"unexpected rejection: {repr e}")

private def rejected (result : Except Rejection (List Summary)) (reason : Failure) (index : Nat) :
    IO Unit := do
  let .error e := result | throw (IO.userError s!"expected rejection at prefix {index}")
  require (e.reason == reason && e.step == index) s!"unexpected rejection: {repr e}"

private def observe (L : Limiter) (method : TimeIntegrator) (dx : Float) (initial : Array Float)
    (timesteps : Array Float) : Array Step := Id.run do
  let mut old := initial
  let mut observed := #[]
  for dt in timesteps do
    let next := burgersStep (.muscl L) method (.uniform dx) dt old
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
    (observed : Array Step) (exactPrefixes : Nat) : IO Unit := do
  let some h := value dx | throw (IO.userError "nonfinite fixture width")
  let summaries ← checked (checkMuscl L method observed.size limits dx initial observed)
  require (summaries.length == observed.size + 1) "missing reported prefix"
  let adapter := musclAdapter L method dx h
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

private def guardProducts (u : Array ℚ) : Array ℚ :=
  Array.ofFn fun i : Fin u.size => (u[i] - u[prevIdx i]) * (u[nextIdx i] - u[i])

private def methodName : TimeIntegrator → String
  | .forwardEuler => "fe"
  | .ssprk2 => "ssprk2"
  | .ssprk3 => "ssprk3"

private def controls : IO Unit := do
  let signedDt : Array Float := #[0.0625, 0.03125]
  for L in #[Limiter.none, .minmod, .mc, .superbee, .vanLeer, .vanAlbada] do
    for method in #[TimeIntegrator.forwardEuler, .ssprk2, .ssprk3] do
      let observed := observe L method 3 signed signedDt
      let reduced := L == .vanAlbada && methodName method == "ssprk3"
      exactReplay L method 3 signed observed (if reduced then 1 else 2)
      if reduced then exactReplay L method 3 #[-2, 1] (observe L method 3 #[-2, 1] signedDt) 2
      IO.println (Json.mkObj [("limiter", toJson (((reprStr L).splitOn ".").getLast!)),
        ("method", toJson (methodName method)), ("words", toJson (observed.map fun s =>
            s.output.map (fun x => toString x.toBits.toNat)))]).compress
  let plateau : Array Float := #[0.3, 0.3, 0.3, 0.3, 0.3, 0.7]
  let plateauDt : Array Float := #[0.25, 0.25, 0.25]
  for L in #[Limiter.none, .minmod, .mc, .superbee] do
    exactReplay L .forwardEuler 3 plateau (observe L .forwardEuler 3 plateau plateauDt) 3
  for L in #[Limiter.vanLeer, .vanAlbada] do
    rejected (checkMuscl L .forwardEuler 3 limits 3 plateau
      (observe L .forwardEuler 3 plateau plateauDt)) .undecidedSign 2
    let dx : Float := 1/6
    let timeline := Array.replicate 3 (0.125*dx/0.7)
    rejected (checkMuscl L .forwardEuler 3 limits dx plateau
      (observe L .forwardEuler dx plateau timeline)) .undecidedSign 2
    let constant := #[0.5, 0.5, 0.5]
    let zero ← checked (checkMuscl L .forwardEuler 2 ⟨0, 0⟩ 1 constant
      (observe L .forwardEuler 1 constant #[0.125, 0.125]))
    require (zero == [⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩]) "constant zero-guard reports differ"
    let transition : Array Float := #[-0.625, -0.6875, 0.9375, 0.625, -0.9375]
    let q ← stateValues transition
    let before := guardProducts q
    let after := guardProducts (limiterEulerStepArray L (1 : ℚ) (1/8) q)
    for i in [:2] do
      require (decide (before[i]! < 0 ∧ 0 < after[i]!)) "guard transition disappeared"
    exactReplay L .forwardEuler 1 transition (observe L .forwardEuler 1 transition #[0.125, 0.125]) 2
    let h := Float.ofBits 0x1e30000000000000
    let some hq := value h | throw (IO.userError "underflow fixture is nonfinite")
    require (hq == 1/2^540 && limiterSlope L h h == 0 && limiterSlope L hq hq == hq)
      "native underflow fixture no longer changes the sign test"
    let tiny := #[0, h, 2*h, 0]
    rejected (checkMuscl L .forwardEuler 1 limits h tiny (observe L .forwardEuler h tiny #[0.0625]))
      .undecidedSign 1
  let observed := observe .minmod .forwardEuler 3 signed signedDt
  let second := observed[1]!
  let tampered := { second with output := second.output.set! 0 (-second.output[0]!) }
  rejected (checkMuscl .minmod .forwardEuler 2 limits 3 signed #[observed[0]!, tampered]) .wordBinding 2
  let u := (← boxes #[-2, 1]).map (fun d => Eval.mk (p := 80) (.ok d))
  let dt : Eval 80 := ⟨singleton (1/8)⟩
  match (auditedStep .vanAlbada .forwardEuler 0 dt u).bind collect with
  | .error .undefinedDivision => pure ()
  | _ => throw (IO.userError "audited stage did not report its zero-containing width divisor")
  IO.println "E1I-M compiled trajectory controls passed"

private def measureCosts : IO Unit := do
  let n := 4096
  let count := 64
  let initial := Array.ofFn fun i : Fin n => 1 + (i.val % 64).toFloat / 128
  let dx : Float := 1/n.toFloat
  let dt : Float := 1/268435456
  let observed := observe .vanAlbada .ssprk3 dx initial (Array.replicate count dt)
  let start ← IO.monoNanosNow
  let outcome := checkMuscl .vanAlbada .ssprk3 count ⟨1/2^40, 1/2^40⟩ dx initial observed
  let elapsed := (← IO.monoNanosNow) - start
  let label := s!"vanalbada ssprk3 N={n} steps={count} p={musclPrecision} checker_ns={elapsed}"
  match outcome with
  | .ok reports =>
    let width := reports.foldl (fun w s => max w s.width) 0
    let bound := reports.foldl (fun b s => max b s.error) 0
    let some first := reports[1]? | throw (IO.userError "missing first measurement")
    IO.println s!"{label} status=accepted first_width={first.width} max_width={width} max_bound={bound}"
  | .error e => IO.println s!"{label} status=rejected reason={repr e.reason} prefix={e.step}"

def main (args : List String) : IO Unit := do
  controls
  if args.contains "--measure" then measureCosts
