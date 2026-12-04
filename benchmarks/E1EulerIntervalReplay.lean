import CFDLean.Exec.E1.EulerIntervalTrajectory
import CFDLean.Exec.E1.Limiter

open CFDLean.Exec CFDLean.Exec.E1 CFDLean.Exec.E1.Interval
open CFDLean.Exec.FV1D
open scoped CFDLean.Exec.E1 CFDLean.Exec.E1.E1M

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def checked {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error e => throw (IO.userError s!"unexpected rejection: {repr e}")

private def rejected (result : Except Rejection (List Summary)) (reason : Failure) (index : Nat) :
    IO Unit := do
  let .error e := result | throw (IO.userError s!"expected rejection at prefix {index}")
  require (e.reason == reason && e.step == index) s!"unexpected rejection: {repr e}"

private def eulerLimits : Limits := ⟨1/2^48, 1/2^38⟩
private def uniform (dx : Float) : EulerParameters Float := ⟨dx, 2, 0.01, 0.9⟩

private def observe (method : Method) (params : EulerParameters Float) (initial : Array Float)
    (timesteps : Array Float) : Array Step := Id.run do
  let mut old := initial
  let mut observed := #[]
  for dt in timesteps do
    let next := packEuler (eulerStep .firstOrder method.eulerIntegrator (.uniform params.dx)
      params.gamma Float.sqrt (fun _ => true) dt (unpackEuler old))
    observed := observed.push ⟨dt, next⟩
    old := next
  return observed

private def stateValues (state : Array Float) : IO (Array ℚ) :=
  match state.mapM value with
  | some qs => pure qs
  | none => throw (IO.userError "unexpected nonfinite replay state")

private def sqrtRat (q : ℚ) : ℚ := (q.num.natAbs.sqrt : ℚ) / (q.den.sqrt : ℚ)

private def exactReplay (method : Method) (initial : Array Float) (timesteps : Array Float)
    (expected : Array ℚ) : IO Unit := do
  let params := uniform 0.25
  let observed := observe method params initial timesteps
  let summaries ← checked (checkEuler method observed.size eulerLimits params initial observed)
  require (summaries.length == observed.size + 1) "missing reported prefix"
  let adapter := eulerAdapter method params ⟨1/4, 2, 1/100, 9/10⟩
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
  let _ ← checked (checkEuler .forwardEuler 1 eulerLimits base atMargin
    (observe .forwardEuler base atMargin #[dt]))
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
  let stage ← checked (auditedEulerStep .forwardEuler one' two' two' adverse)
  let some q := stage[1]? | throw (IO.userError "missing adverse stage")
  let d ← checked (q 0).result
  require (d.hi < 0) "expected strictly negative intermediate density"
  let .error .invalidParameters := auditedEulerStep .ssprk3 one' two' two' adverse
    | throw (IO.userError "inadmissible SSP stage accepted")
  let vacuum := packEuler (Array.replicate 8 (triple (margin/2) 0 (margin/2)))
  for method in [Method.forwardEuler, .ssprk3] do
    rejected (checkEuler method 1 eulerLimits base vacuum (observe method base vacuum #[dt]))
      .invalidParameters 1
  let (params, waveDt, initial) := waveSetup 16 0.01
  let observed := observe .ssprk3 params initial #[waveDt, waveDt]
  let successor := observed[1]!
  let original := successor.output[2]!
  for (w, reason) in [(-original, Failure.wordBinding), (Float.ofBits 0x7ff0000000000000, .nonfinite)] do
    let damaged := observed.set! 1 { successor with output := successor.output.set! 2 w }
    rejected (checkEuler .ssprk3 2 eulerLimits params initial damaged) reason 2
  rejected (checkEuler .ssprk3 0 eulerLimits params initial #[]) .resourceLimit 0
  rejected (checkEuler .ssprk3 2 eulerLimits { params with gamma := 1 } initial observed) .invalidParameters 0

private def measureEuler : IO Unit := do
  for (method, name, productionPrefix) in [(Method.forwardEuler, "fe", 19), (.ssprk3, "ssprk3", 11)] do
    for (n, k, cfl) in ([(16, 8, 0.01), (64, 16, 0.01), (16, 24, 0.5)] : List (Nat × Nat × Float)) do
      let (params, dt, initial) := waveSetup n cfl
      let observed := observe method params initial (Array.replicate k dt)
      let started ← IO.monoNanosNow
      let result := checkEuler method k eulerLimits params initial observed
      let elapsed := (← IO.monoNanosNow) - started
      let label := s!"E1E-wave {name} N={n} K={k} p={eulerPrecision} cfl={cfl}"
      if cfl == 0.5 then
        rejected result .widthBudget productionPrefix
        IO.println s!"{label} outcome=rejected reason=width-budget prefix={productionPrefix} checker_ns={elapsed}"
      else
        let reports ← checked result
        let some first := reports[1]? | throw (IO.userError "no measured prefix")
        let width := reports.foldl (fun w r => max w r.width) 0
        let bound := reports.foldl (fun b r => max b r.error) 0
        IO.println s!"{label} outcome=accepted first_width={first.width} max_width={width} max_bound={bound} checker_ns={elapsed}"

def main (args : List String) : IO Unit := do
  sqrtControls
  rejectionControls
  let constant := packEuler (Array.replicate 4 (triple (2 : Float) 1 1.25))
  let exactConstant : Array ℚ := packEuler (Array.replicate 4 (triple (2 : ℚ) 1 (5/4)))
  for method in [Method.forwardEuler, .ssprk3] do
    exactReplay method constant #[0.03125, 0.03125] exactConstant
  exactReplay .forwardEuler #[2, 1, 1.25, 4, 2, 2.5, 2, 1, 1.25, 4, 2, 2.5] #[0.03125]
    #[19/8, 19/16, 95/64, 29/8, 29/16, 145/64, 19/8, 19/16, 95/64, 29/8, 29/16, 145/64]
  IO.println "E1E square-root, admissibility, exact trajectory and word-binding controls passed."
  if args.contains "--measure" then measureEuler
