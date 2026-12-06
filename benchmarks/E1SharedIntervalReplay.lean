import CFDLean.Exec.E1.SharedInterval
import Lean.Data.Json
import CFDLean.Exec.E1.ExactStep

open CFDLean.Exec
open CFDLean.Exec.E1
open CFDLean.Exec.E1.Interval
open scoped CFDLean.Exec.E1

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def compareCheckers (method : Method) (p count : Nat) (limits : Limits) (dx : Float)
    (initial : Array Float) (steps : Array Step) : IO (Except Rejection (List Summary)) := do
  let shared := checkSharedBurgers method p count limits dx initial steps
  let legacy := checkBurgers method p count limits dx initial steps
  let agrees := match shared, legacy with
    | .ok a, .ok b => a == b
    | .error a, .error b => a.reason == b.reason && a.step == b.step
    | _, _ => false
  require agrees "shared and legacy interval checkers disagree"
  return shared

private def accepted (claim : Except Rejection (List Summary)) : IO (List Summary) :=
  match claim with
  | .ok summary => pure summary
  | .error e => throw (IO.userError s!"unexpected rejection: {repr e}")

private def rejected (claim : Except Rejection (List Summary)) (reason : Failure) (stepIndex : Nat) : IO Unit := do
  match claim with
  | .ok _ => throw (IO.userError s!"expected rejection at prefix {stepIndex}")
  | .error e => do
    require (e.reason == reason && e.step == stepIndex) s!"unexpected rejection: {repr e}"
    IO.println s!"rejection reason={repr e.reason} step={e.step}"

private def observe (method : Method) (dx : Float) (initial : Array Float)
    (timesteps : Array Float) : IO (Array Step) := do
  let mut old := initial
  let mut observed := #[]
  for dt in timesteps do
    let next := method.sharedStep dx dt old
    require (next.map Float.toBits == (method.step dx dt old).map Float.toBits)
      "shared and legacy successor words disagree"
    observed := observed.push ⟨dt, next⟩
    old := next
  return observed

private def feWords : Array (Array UInt64) := #[
  #[0x3feeaaaaaaaaaaab, 0x3ffc555555555555, 0x3fd1555555555555],
  #[0x3fedaa38e38e38e4, 0x3ff9e28e38e38e39, 0x3fdd215555555555],
  #[0x3fecf709ca28086e, 0x3ff81a7740f14044, 0x3fe2d407b3f5770c]]
private def sspWords : Array (Array UInt64) := #[
  #[0x3feecf235ef11350, 0x3ffce53ee513889a, 0x3fcd997b5b9f6de9],
  #[0x3fee51e872638f7e, 0x3ffbadb447a28028, 0x3fd4a55dfcaee05a]]

private def limits : Limits := ⟨1/2^60, 1/2^50⟩

private def stateValues (state : Array Float) : IO (Array ℚ) :=
  match state.mapM value with
  | some qs => pure qs
  | none => throw (IO.userError "unexpected nonfinite state")

private def exactBoxes (initial : Array ℚ) : IO (Array Interval.Dyadic) :=
  match initial.mapM Interval.singleton with
  | .ok box => pure box
  | .error e => throw (IO.userError s!"unexpected singleton failure: {repr e}")

private def short (method : Method) : IO Unit := do
  let initial : Array Float := #[1, 2, 0]
  let dx : Float := 3
  let ts : Array Float := if method == Method.forwardEuler then #[0.25, 0.25, 0.25] else #[0.25, 0.125]
  let observed ← observe method dx initial ts
  let expected := if method == Method.forwardEuler then feWords else sspWords
  require (observed.map (fun s => s.output.map Float.toBits) == expected) "short replay words differ"
  let summaries ← accepted (← compareCheckers method 80 ts.size limits dx initial observed)
  let budget : ℚ := 1/2^52
  let independent := match method with
    | .forwardEuler =>
      checkPropagation dx 0.25 2 (#[initial] ++ observed.map Step.output) (Array.replicate ts.size budget)
    | .ssprk3 =>
      let stageTrace := observed.mapIdx fun i (s : Step) =>
        SSPRK3.observe dx s.dt (if i = 0 then initial else observed[i-1]!.output)
          ⟨budget, budget, budget, budget, budget⟩
      SSPRK3.checkTrace dx 2 initial ts.size SSPRK3.coefficientWords stageTrace
  let some l1 := independent | throw (IO.userError "independent propagation check rejected")
  let expectedL1 : List ℚ := if method == Method.forwardEuler then [0, 9/2^52, 18/2^52, 27/2^52]
      else [0, 57/2^53, 57/2^52]
  require (l1 == expectedL1 && summaries.length == ts.size + 1) "short prefix summaries differ"
  let adapter := sharedBurgersAdapter method 80 dx 3
  let mut exactState ← stateValues initial
  let mut box ← exactBoxes exactState
  for k in [:observed.size] do
    let some s := observed[k]? | throw (IO.userError "missing observed step")
    let some dt := value s.dt | throw (IO.userError "unexpected nonfinite timestep")
    exactState := method.step (3 : ℚ) dt exactState
    let .ok next := adapter.enclose dt box | throw (IO.userError "exact overlap control rejected")
    let words ← stateValues s.output
    require (exactState.size == next.size && words.size == next.size) "short overlap shape"
    let mut weighted : ℚ := 0
    let mut maxError : ℚ := 0
    let mut maxWidth : ℚ := 0
    for i in [:next.size] do
      let some x := next[i]? | throw (IO.userError "missing cell enclosure")
      let q := exactState[i]!
      let w := words[i]!
      let b := cellBound w x
      require (decide (x.lo ≤ q ∧ q ≤ x.hi ∧ |w-q| ≤ b)) "exact value outside the certified interval"
      weighted := weighted + 3*b
      maxError := max maxError b
      maxWidth := max maxWidth (x.hi-x.lo)
    let some summary := summaries[k+1]? | throw (IO.userError "missing interval summary")
    let some bound := l1[k+1]? | throw (IO.userError "missing comparison summary")
    require (summary == (⟨maxWidth, maxError⟩ : Summary)) "checker summary differs from replayed interval"
    let bits := Lean.Json.compress (Lean.toJson (s.output.map (·.toBits.toNat)))
    IO.println s!"{repr method} prefix={k+1} width={maxWidth} interval_cell={maxError} interval_L1={weighted} comparison_L1={bound} comparison_cell={bound/3} words={bits}"
    box := next

private def controls : IO Unit := do
  short .forwardEuler
  short .ssprk3
  let near : Array Float := #[Float.ofBits 0x3ae0000000000000, 0]
  require (value near[0]! == some (1/2^81)) "near-sonic input word differs"
  let nearTrace ← observe .forwardEuler 1 near #[0.125]
  let _ ← accepted (← compareCheckers .forwardEuler 80 1 limits 1 near nearTrace)
  let plateau : Array Float := #[0.3, 0.3, 0.3, 0.3, 0.3, 0.7]
  for method in #[Method.forwardEuler, .ssprk3] do
    let observed ← observe method 3 plateau (Array.replicate 3 0.25)
    let reports ← accepted (← compareCheckers method 80 3 limits 3 plateau observed)
    let maximum := reports.foldl (fun w s => max w s.width) 0
    require (maximum == (if method == Method.forwardEuler then 6 else 22) / 2^80) "plateau width differs"
    let box ← exactBoxes (← stateValues plateau)
    if method == Method.forwardEuler then
      let .ok first := (sharedBurgersAdapter method 80 3 3).enclose (1/4) box
        | throw (IO.userError "plateau interval step failed")
      let some l := first[2]? | throw (IO.userError "missing first plateau cell")
      let some r := first[3]? | throw (IO.userError "missing second plateau cell")
      require (decide (l.lo = r.lo ∧ r.lo < l.hi ∧ l.hi = r.hi)) "plateau no longer tests coincident intervals"
    IO.println s!"{repr method} plateau max_width={maximum}"
  let zero := #[Float.ofBits 0x8000000000000000]
  let observed ← observe .forwardEuler 1 zero #[0]
  require (observed[0]!.output[0]!.toBits == 0x8000000000000000) "singleton tie word differs"
  let _ ← accepted (← compareCheckers .forwardEuler 80 1 ⟨0, 0⟩ 1 zero observed)
  rejected (← compareCheckers .forwardEuler 80 1 ⟨0, 0⟩ 1 zero #[⟨0, #[0]⟩]) .wordBinding 1
  let initial : Array Float := #[0.5, 0.75, 0.625]
  let observed ← observe .forwardEuler 3 initial (Array.replicate 3 0.125)
  let _ ← accepted (← compareCheckers .forwardEuler 64 3 ⟨1, 1⟩ 3 initial observed)
  rejected (← compareCheckers .forwardEuler 64 3 ⟨1/2^64, 1⟩ 3 initial observed) .widthBudget 2
  rejected (← compareCheckers .forwardEuler 64 3 ⟨1, 0⟩ 3 initial observed) .errorBudget 1
  let invalid := Float.ofBits 0x7ff0000000000000
  let one := observed[0]!
  rejected (← compareCheckers .forwardEuler 64 1 ⟨1, 1⟩ invalid initial #[one]) .nonfinite 0
  rejected (← compareCheckers .forwardEuler 64 1 ⟨1, 1⟩ 3 initial
    #[{one with output := one.output.set! 0 invalid}]) .nonfinite 1
  rejected (← compareCheckers .forwardEuler 64 1 ⟨1, 1⟩ 3 initial
    #[{one with output := one.output.set! 0 (-one.output[0]!)}]) .wordBinding 1
  rejected (← compareCheckers .forwardEuler 64 1 ⟨1, 1⟩ 3 initial #[{one with dt := -0.125}]) .invalidParameters 1
  rejected (← compareCheckers .forwardEuler 64 1 ⟨1, 1⟩ 0 initial #[one]) .invalidParameters 0
  rejected (← compareCheckers .forwardEuler 15 1 ⟨1, 1⟩ 3 initial #[one]) .resourceLimit 0
  rejected (← compareCheckers .forwardEuler 64 257 ⟨1, 1⟩ 3 initial (Array.replicate 257 one)) .resourceLimit 0
  rejected (← compareCheckers .forwardEuler 64 1 ⟨1, -1⟩ 3 initial #[one]) .invalidParameters 0
  rejected (← compareCheckers .forwardEuler 64 1 ⟨1, (2 : ℚ)^2048⟩ 3 initial #[one]) .invalidParameters 0
  rejected (← compareCheckers .forwardEuler 64 1 ⟨1, 1⟩ 3 initial #[{one with output := #[]}]) .shape 1
  let z : Eval 80 := 0
  let badDiv := z/z
  let large : Eval 80 := ⟨let x := (2 : ℚ)^1025; round 80 x x⟩
  match (badDiv*z).result, (z*large).result with
  | .error .undefinedDivision, .error .endpointLimit => IO.println "absorbing arithmetic errors preserved"
  | _, _ => throw (IO.userError "absorbing arithmetic errors were lost")

private def measureCosts : IO Unit := do
  for (n, count) in #[(64, 8), (512, 16), (4096, 8)] do
    let initial := Array.ofFn fun i : Fin n => 0.5 + ((17*i.val % 127).toFloat / 256)
    let dx := 1 / n.toFloat
    let ts := Array.replicate count (0.125 / n.toFloat)
    for method in #[Method.forwardEuler, .ssprk3] do
      let observed ← observe method dx initial ts
      for p in #[64, 80] do
        let start ← IO.monoNanosNow
        let reports ← accepted (checkSharedBurgers method p count ⟨1/2^40, 1/2^40⟩ dx initial observed)
        let elapsed := (← IO.monoNanosNow) - start
        let width := reports.foldl (fun w s => max w s.width) 0
        let bound := reports.foldl (fun w s => max w s.error) 0
        let some first := reports[1]? | throw (IO.userError "missing first measurement")
        IO.println s!"{repr method} N={n} steps={count} p={p} status=accepted first_width={first.width} max_width={width} max_bound={bound} checker_ns={elapsed}"

def main (args : List String) : IO Unit := do
  controls
  if args.contains "--measure" then measureCosts
