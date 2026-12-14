import CFDLean.Exec.E1.EulerIntervalTrajectory
import CFDLean.Exec.E1.Limiter
import Lean.Data.Json

open Lean

open CFDLean.Exec CFDLean.Exec.E1 CFDLean.Exec.E1.Interval
open CFDLean.Exec.FV1D
open scoped CFDLean.Exec.E1 CFDLean.Exec.E1.E1M

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def checked {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error e => throw (IO.userError s!"unexpected rejection: {repr e}")

private def reasonName (e : Failure) : String := ((reprStr e).splitOn ".").getLast!

private def resultJson (result : Except Rejection (List Summary)) : Json :=
  match result with
  | .error e => Json.mkObj [("status", toJson "rejected"), ("reason", toJson (reasonName e.reason)),
      ("step", toJson e.step)]
  | .ok values => Json.mkObj [("status", toJson "accepted"), ("summaries", toJson (values.map fun r =>
      Json.mkObj [("width", toJson (toString r.width)), ("bound", toJson (toString r.error))]))]

private def rejected (result : Except Rejection (List Summary)) (reason : Failure) (index : Nat) :
    IO Unit := do
  let .error e := result | throw (IO.userError s!"expected rejection at prefix {index}")
  require (e.reason == reason && e.step == index) s!"unexpected rejection: {repr e}"
  IO.println (resultJson result).compress


private structure WordsStep where
  dt : Nat
  output : Array Nat
  deriving FromJson, ToJson

private structure EulerTrace where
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
  deriving FromJson, ToJson

private def methodName : Method → String
  | .forwardEuler => "fe"
  | .ssprk3 => "ssprk3"

private def traceWords (method : Method) (params : EulerParameters Float) (limits : Limits)
    (initial : Array Float) (steps : Array Step) : EulerTrace :=
  let word (x : Float) := x.toBits.toNat
  ⟨methodName method, word params.dx, word params.gamma, word params.cfl, word params.cflMax,
    initial.map word, steps.size, (limits.width.num, limits.width.den), (limits.error.num, limits.error.den),
    steps.map fun s => ⟨word s.dt, s.output.map word⟩⟩

private def emitTrace (label : String) (trace : EulerTrace) (result : Except Rejection (List Summary))
    (timings : Option (Nat × Nat) := none) : IO Unit :=
  IO.println (Json.mkObj [("label", toJson label), ("trace", toJson trace),
    ("result", resultJson result), ("checker_ns", toJson timings)]).compress

private def eulerLimits : Limits := ⟨1/2^48, 1/2^38⟩
private def uniform (dx : Float) : EulerParameters Float := ⟨dx, 2, 0.01, 0.9⟩

private def observe (method : Method) (params : EulerParameters Float) (initial : Array Float)
    (timesteps : Array Float) : IO (Array Step) := do
  let mut old := initial
  let mut observed := #[]
  for dt in timesteps do
    let next := packEuler (sharedEulerStep method params.dx params.gamma Float.sqrt dt (unpackEuler old))
    observed := observed.push ⟨dt, next⟩
    old := next
  return observed

private def stateValues (state : Array Float) : IO (Array ℚ) :=
  match state.mapM value with
  | some qs => pure qs
  | none => throw (IO.userError "unexpected nonfinite replay state")

private def sqrtRat (q : ℚ) : ℚ := (q.num.natAbs.sqrt : ℚ) / (q.den.sqrt : ℚ)

private def exactReplay (label : String) (method : Method) (initial : Array Float) (timesteps : Array Float)
    (expected : Array ℚ) : IO Unit := do
  let params := uniform 0.25
  let observed ← observe method params initial timesteps
  let result := checkSharedEuler method observed.size eulerLimits params initial observed
  let summaries ← checked result
  require (summaries.length == observed.size + 1) "missing reported prefix"
  let adapter := sharedEulerAdapter method params ⟨1/4, 2, 1/100, 9/10⟩
  let mut q ← stateValues initial
  let mut box ← checked (q.mapM singleton)
  for k in [:observed.size] do
    let s := observed[k]!
    let some dt := value s.dt | throw (IO.userError "nonfinite fixture timestep")
    let next ← checked (adapter.enclose dt box)
    let words ← stateValues s.output
    q := packEuler (eulerStep .firstOrder method.eulerIntegrator (.uniform (1/4 : ℚ))
      2 sqrtRat (fun _ => true) dt (unpackEuler q))
    require (q == expected && q.size == words.size && q.size == next.size) "exact successor mismatch"
    let mut width : ℚ := 0
    let mut bound : ℚ := 0
    for i in [:next.size] do
      let some d := next[i]? | throw (IO.userError "missing replay component")
      let exact := q[i]!
      let w := words[i]!
      require (d.lo ≤ exact && exact ≤ d.hi && |w-exact| ≤ cellBound w d) "exact component escapes bound"
      width := max width (d.hi-d.lo)
      bound := max bound (cellBound w d)
    let some report := summaries[k+1]? | throw (IO.userError "missing summary")
    require (report.width == width && report.error == bound) "incorrect reported maxima"
    box := next
  emitTrace label (traceWords method params eulerLimits initial observed) result

private def sqrtControls : IO Unit := do
  for (input, exact) in ([(0, 0), (9/4, 3/2)] : List (ℚ × ℚ)) do
    let root ← checked (sqrtInterval 80 (← checked (singleton input)))
    require (root.lo == exact && root.hi == exact) "expected exact square root"
  let root ← checked (sqrtInterval 80 (← checked (singleton 2)))
  require (root.lo^2 < 2 && 2 < root.hi^2 && root.hi-root.lo == 1/2^80) "sqrt(2) outward bounds"
  let negative ← checked (round 80 (-1) 4)
  let .error .invalidParameters := sqrtInterval 80 negative | throw (IO.userError "negative root accepted")
  require ((Float.sqrt (Float.ofBits 1)).toBits == 0x1e60000000000000) "smallest binary64 root"

private def floatWave (n : Nat) : Array Float :=
  packEuler (Array.ofFn fun i : Fin n =>
    let x := (i.val.toFloat + 0.5) / n.toFloat
    let density := 1 + x*x*(1-x)*(1-x)
    triple density (density*0.25) (1 + 0.5*density*0.25*0.25))

private def waveSetup (n : Nat) (cfl : Float) : EulerParameters Float × Float × Array Float := Id.run do
  let initial := floatWave n
  let params := { (uniform (1/n.toFloat)) with cfl }
  let model := euler (1 : Float) 2 params.gamma Float.abs Float.sqrt (fun l r => if l < r then r else l)
  let speed := (unpackEuler initial).foldl (fun ma q => max ma (model.speed q q)) 0
  return (params, (cfl*params.dx)/speed, initial)

private def rejectionControls : IO Unit := do
  let base := uniform 1
  let dt : Float := 0.03125
  let margin : Float := 1/16777216
  let atMargin := #[margin, 0, margin]
  let marginTrace ← observe .forwardEuler base atMargin #[dt]
  let _ ← checked (checkSharedEuler .forwardEuler 1 eulerLimits base atMargin marginTrace)
  let mixed ← checked (round 80 0 2)
  let one ← checked (singleton 1)
  let zero ← checked (singleton 0)
  let two ← checked (singleton 2)
  let one' : Eval 80 := ⟨.ok one⟩
  let two' : Eval 80 := ⟨.ok two⟩
  let .error .invalidParameters := auditEulerState two' (triple one' ⟨.ok mixed⟩ one')
    | throw (IO.userError "mixed pressure box accepted")
  let half ← checked (singleton (1/2))
  let half' : Eval 80 := ⟨.ok half⟩
  let adverse := #[triple half' ⟨.ok zero⟩ half', triple two' ⟨.ok zero⟩ two']
  let stage ← checked (sharedAuditedEulerStep .forwardEuler one' two' two' adverse)
  let .error .invalidParameters := sharedAuditedEulerStep .ssprk3 one' two' two' adverse
    | throw (IO.userError "shared stage accepted an inadmissible input")
  let some q := stage[1]? | throw (IO.userError "missing adverse stage")
  let d ← checked (q 0).result
  require (d.hi < 0) "expected strictly negative intermediate density"
  let vacuum := packEuler (Array.replicate 8 (triple (margin/2) 0 (margin/2)))
  for method in [Method.forwardEuler, .ssprk3] do
    let trace ← observe method base vacuum #[dt]
    rejected (checkSharedEuler method 1 eulerLimits base vacuum trace)
      .invalidParameters 1
  let (params, waveDt, initial) := waveSetup 16 0.01
  let observed ← observe .ssprk3 params initial #[waveDt, waveDt]
  let successor := observed[1]!
  let original := successor.output[2]!
  for (w, reason) in [(-original, Failure.wordBinding), (Float.ofBits 0x7ff0000000000000, .nonfinite)] do
    let damaged := observed.set! 1 { successor with output := successor.output.set! 2 w }
    rejected (checkSharedEuler .ssprk3 2 eulerLimits params initial damaged) reason 2
  rejected (checkSharedEuler .ssprk3 0 eulerLimits params initial #[]) .resourceLimit 0
  rejected (checkSharedEuler .ssprk3 2 eulerLimits { params with gamma := 1 } initial observed) .invalidParameters 0

private def decodeWord (word : Nat) : IO Float := do
  require (word < 2^64) "recorded word exceeds binary64 width"
  return Float.ofBits word.toUInt64

private def decodeBudget (parts : Int × Nat) : IO Rat := do
  require (parts.2 != 0) "recorded budget has a zero denominator"
  return (parts.1 : Rat) / (parts.2 : Rat)

private def replayDriver (path : String) : IO Unit := do
  let input : EulerTrace ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  let some method := ([("fe", Method.forwardEuler), ("ssprk3", .ssprk3)] : List (String × Method)).lookup input.method
    | throw (IO.userError "invalid recorded time integrator")
  let params : EulerParameters Float :=
    ⟨← decodeWord input.dx, ← decodeWord input.gamma, ← decodeWord input.cfl, ← decodeWord input.cflMax⟩
  let initial ← input.initial.mapM decodeWord
  let limits := ⟨← decodeBudget input.widthBudget, ← decodeBudget input.errorBudget⟩
  let steps ← input.steps.mapM fun step => do
    return (⟨← decodeWord step.dt, ← step.output.mapM decodeWord⟩ : Step)
  let result := checkSharedEuler method input.count limits params initial steps
  IO.println (resultJson result).compress

private def controls : IO Unit := do
  sqrtControls
  rejectionControls
  let constant := packEuler (Array.replicate 4 (triple (2 : Float) 1 1.25))
  let exactConstant : Array ℚ := packEuler (Array.replicate 4 (triple (2 : ℚ) 1 (5/4)))
  for method in [Method.forwardEuler, .ssprk3] do
    exactReplay s!"constant-{methodName method}" method constant #[0.03125, 0.03125] exactConstant
  exactReplay "alternating-fe" .forwardEuler #[2, 1, 1.25, 4, 2, 2.5, 2, 1, 1.25, 4, 2, 2.5] #[0.03125]
    #[19/8, 19/16, 95/64, 29/8, 29/16, 145/64, 19/8, 19/16, 95/64, 29/8, 29/16, 145/64]
  IO.println "E1E square-root, admissibility, exact trajectory and word-binding controls passed."
  for method in [Method.forwardEuler, .ssprk3] do
    exactReplay s!"singleton-{methodName method}" method #[2, 1, 1.25] #[0.03125] #[2, 1, 5/4]

def main (args : List String) : IO Unit := do
  match args with
  | [] => controls
  | [path] => replayDriver path
  | _ => throw (IO.userError "usage: e1SharedEulerIntervalReplay [driver-trace.json]")
