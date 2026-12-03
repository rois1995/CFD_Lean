import RunOutput
import CFDLean.Exec.EulerReconstruction
import CFDLean.Exec.E1.SSPRK3Checker
import FV1DUnifiedDriver

open CFDLean.Exec Lean
open FV1DDriver
open CFDLean.Exec.FV1D (burgersStep eulerStep eulerForwardEuler eulerBlend)

private def usageFV : String :=
  "output options: --output DIRECTORY [--snapshot-every STEPS] [--e1-budget NUM/DEN] [--e1s-budget NUM/DEN]\nusage: fv1d --model burgers [N] [steps] [cfl] [--weno | --muscl | --limiter NAME] [--widths CSV] [--dump]\n\
   or:    fv1d --model euler [N] [--muscl | --weno] [--widths CSV] [--dump]\n\
   or:    fv1d --model burgers|euler N (--final-time T | --steps K) [--integrator fe|ssprk2|ssprk3]\n\
          [--cfl NU] [--timestep fixed|adaptive] [--weno | --muscl | --limiter NAME] [--widths CSV] [--dump]\n\
   Unified --muscl is unlimited for both models. --limiter NAME selects NAME with or without --muscl.\n\
   Legacy Euler --muscl uses minmod. Legacy CLI retirement is planned after PR-B."

private def parseWidths (n : Nat) (csv : String) : Except String (Array Float) := do
  let some ws := (csv.splitOn ",").mapM parseFloat? | throw "widths must be unsigned decimals"
  let widths := ws.toArray
  if widths.size != n then throw "expected one width per cell"
  if !widths.all (fun w => w.isFinite && w > 0) then throw "each width must be finite and positive"
  if Float.abs (widths.sum - 1) > 1e-12 then throw "widths must sum to one on the unit interval"
  return widths

private def integral (w u : Array Float) : Float := (Array.zipWith (· * ·) w u).sum

private def centers (widths : Array Float) : Array Float := Id.run do
  let mut left := 0.0
  let mut xs := #[]
  for w in widths do
    xs := xs.push (left + w / 2)
    left := left + w
  return xs

private def output1d (output : Option RunOutput.Options) (args : List String)
    (model spatial integrator : String) (limiter : Option String) (widths xs : Array Float)
    (explicitWidths : Bool) (components : List String) (initial : Array (List Float))
    (cfl : Float) (policy : String) (parameters : List (String × Json))
    (extra : List (String × Json) := []) : IO (Option RunOutput.Writer) :=
  output.mapM fun options => RunOutput.start options
    (Array.zipWith (fun w x => { x := x, measure := w }) widths xs) components initial ([
      ("executable", toJson "fv1d"), ("model", toJson model), ("flux", toJson "rusanov"),
      ("reconstruction", toJson spatial), ("time_integrator", toJson integrator),
      ("limiter", toJson limiter), ("arguments", toJson args), ("cfl_limit", RunOutput.number cfl),
      ("timestep_policy", toJson policy), ("parameters", Json.mkObj parameters),
      ("mesh", Json.mkObj [("dimension", toJson (1 : Nat)), ("cells", toJson widths.size),
        ("kind", toJson (if explicitWidths then "explicit-widths" else "uniform")),
        ("domain", toJson ([0,1] : List Nat)), ("boundary", toJson "periodic")])] ++ extra)

private def binary64Word (x : Float) : String := toString x.toBits.toNat

private def sha256 (args : Array String) (input : Option String := none) : IO String := do
  let result ← IO.Process.output { cmd := "sha256sum", args } input
  let hash := (result.stdout.take 64).toString
  unless result.exitCode == 0 && hash.length == 64 && hash.toList.all (fun c => "0123456789abcdef".contains c) do
    throw (IO.userError "unable to obtain E1 SHA-256 provenance")
  return hash

private def e1Revision (flag : String) : IO String := do
  let revision := (← IO.getEnv "CFDLEAN_REVISION").getD ""
  unless revision.length == 40 && revision.toList.all (fun c => "0123456789abcdef".contains c) do
    throw (IO.userError (flag ++ " requires the full build commit in CFDLEAN_REVISION"))
  return revision

private def e1Stage (budget : Rat) (revision : String) (dx dt : Float)
    (u first : Array Float) : IO (List (String × Json)) := do
  let words := toJson (u.map binary64Word)
  let accepted := E1.checkStep dx dt u budget
  let app ← IO.appPath
  let exeHash ← sha256 #["--zero", "--", app.toString]
  let inputHash ← sha256 #[] (some words.compress)
  return [
    ("status", toJson (if accepted then "accepted" else "rejected")),
    ("run_step", toJson (1 : Nat)), ("ssprk_stage", toJson (1 : Nat)),
    ("scope", toJson "one-uniform-first-order-burgers-forward-euler-stage"),
    ("checker", toJson "CFDLean.Exec.E1.checkStep"), ("checker_result", toJson accepted),
    ("claimed_build_revision", toJson revision), ("executable_sha256", toJson exeHash),
    ("lean_toolchain", toJson Lean.versionString), ("arithmetic_backend", toJson "Float/binary64"),
    ("word_encoding", toJson "decimal strings of unsigned binary64 words in cell order"),
    ("dx_word", toJson (binary64Word dx)), ("dt_word", toJson (binary64Word dt)),
    ("input_words", words), ("input_words_sha256", toJson inputHash),
    ("output_words", toJson (first.map binary64Word)),
    ("native_execution", toJson "assumed-faithful"),
    ("trust_assumptions", toJson ["Faithful execution of the compiled kernel and faithful recovery of its binary64 output words.",
      "Faithful execution of the compiled checker and accurate caller-supplied build revision."]),
    ("excluded", toJson ["initialization", "timestep-selection", "other-stages", "SSPRK3-composition",
      "trajectory", "driver-and-diagnostics", "discretization-error"])]

private def e1sTrace (revision : String) (dx radius : Float) (initial : Array Float)
    (steps : Nat) (traceSteps : Array E1.SSPRK3.Step) : IO (List (String × Json)) := do
  let coefficients := E1.SSPRK3.kernelCoefficientWords
  let bounds := E1.SSPRK3.checkTrace dx radius initial steps coefficients traceSteps
  let words (u : Array Float) := toJson (u.map binary64Word)
  let input := words initial
  let inputHash ← sha256 #[] (some input.compress)
  let executable ← IO.appPath
  let executableHash ← sha256 #["--zero", "--", executable.toString]
  let record (s : E1.SSPRK3.Step) := Json.mkObj [
    ("dt_word", toJson (binary64Word s.dt)), ("first", words s.first), ("second", words s.second),
    ("blend", words s.blend), ("third", words s.third), ("output", words s.output),
    ("budgets", toJson ([s.budget.e1, s.budget.e2, s.budget.r2, s.budget.e3, s.budget.r3].map toString))]
  return [
    ("status", toJson (if bounds.isSome then "accepted" else "rejected")),
    ("checker", toJson "CFDLean.Exec.E1.SSPRK3.checkTrace"), ("checker_result", toJson bounds.isSome),
    ("scope", toJson "uniform-first-order-burgers-ssprk3-discrete-trajectory"),
    ("claimed_build_revision", toJson revision), ("executable_sha256", toJson executableHash),
    ("lean_toolchain", toJson Lean.versionString), ("arithmetic_backend", toJson "Float/binary64"),
    ("word_encoding", toJson "decimal strings of unsigned binary64 words in cell order"),
    ("coefficient_words", toJson (coefficients.map fun w => toString w.toNat)),
    ("expected_coefficient_words", toJson (E1.SSPRK3.coefficientWords.map fun w => toString w.toNat)),
    ("dx_word", toJson (binary64Word dx)), ("box_radius_word", toJson (binary64Word radius)),
    ("cfl_rule", toJson "4*A*dt<=dx on decoded values at every step"),
    ("steps", toJson steps), ("input_words", input), ("input_words_sha256", toJson inputHash),
    ("budget_order", toJson ["e1", "e2", "r2", "e3", "r3"]), ("trace", toJson (traceSteps.map record)),
    ("native_execution", toJson "assumed-faithful"),
    ("trust_assumptions", toJson ["Faithful compiled kernel and checker execution and faithful recovery of their binary64 words.",
      "Accurate caller-supplied build revision."]),
    ("excluded", toJson ["initialization", "timestep-selection", "driver-and-diagnostics", "discretization-error"])] ++
    (match bounds, E1.value dx with
     | some bs, some x => [
        ("weighted_l1_prefix_bounds", toJson (bs.map toString)),
        ("weighted_l1_total_bound", toJson (bs.getLast?.map toString)),
        ("per_cell_prefix_bounds", toJson (bs.map fun b => toString (b / x)))]
     | _, _ => [])

private def burgersInitial (n : Nat) (dx : Float) (widths : Option (Array Float)) : Array Float :=
  let tau := 4 * Float.acos 0
  match widths with
    | none => Array.ofFn fun i : Fin n => 0.5 + Float.sin (tau * (i.val.toFloat + 0.5) * dx)
    | some w => (centers w).map fun x => 0.5 + Float.sin (tau * x)

private def runBurgers (n steps : Nat) (cfl : Float) (opts : Opts) (widths : Option (Array Float))
    (output : Option RunOutput.Options) (args : List String) : IO UInt32 := do
  let muscl := opts.limiter.orElse fun _ => if opts.muscl then some Limiter.none else none
  let dx := 1 / n.toFloat
  let u0 := burgersInitial n dx widths
  let minWidth := widths.elim dx minArray
  let radius := max (Float.abs (maxArray u0)) (Float.abs (minArray u0))
  let dt := cfl * minWidth / radius
  let spacing := if widths.isSome then "min width" else "dx"
  let scheme := if opts.weno then "WENO-JS5" else schemeName muscl
  IO.println s!"N = {n}  steps = {steps}  cfl = {cfl}  {spacing} = {sci minWidth}  dt = {sci dt}  scheme = {scheme}"
  let reportState (label : String) (v : Array Float) := match widths with
    | none => report label dx v
    | some w => IO.println s!"{label}: integral = {sci (integral w v)}  min = {sci (minArray v)}  \
        max = {sci (maxArray v)}  TV = {sci (totalVariationArray v)}"
  let note := if opts.weno || widths.isSome then "" else " " ++ uniformNote muscl cfl
  IO.println s!"note: Float arithmetic is not verified.{note}"
  reportState "initial" u0
  let step := if opts.weno then burgersWenoSsprk3 1e-6 dt (widths.getD (Array.replicate n dx)) else match widths, muscl with
    | none, none => ssprk3StepArray dx dt
    | none, some l => limiterSsprk3StepArray l dx dt
    | some w, some l => nuLimiterSsprk3StepArray l dt w
    | some w, none =>
      let e := FV1D.nonuniformStepArray FV1D.burgers 0.5 dt w
      fun u => axpby Scalar.third u Scalar.twoThirds
        (e (axpby Scalar.threeQuarters u Scalar.quarter (e (e u))))
  let w := widths.getD (Array.replicate n dx)
  let xs := match widths with
    | some _ => centers w
    | none => Array.ofFn fun i : Fin n => (i.val.toFloat + 0.5) * dx
  let spatial := if opts.weno then "weno-js5" else if muscl.isSome then "muscl" else "first-order"
  let rows := Array.map (fun q : Float => [q])
  let inScope := spatial == "first-order" && widths.isNone && steps > 0
  let request := if inScope then output.bind (·.e1Budget) else none
  let trajectoryRequest := if inScope then output.bind (·.e1sBudget) else none
  let revision ← request.mapM (fun _ => e1Revision "--e1-budget")
  let trajectoryRevision ← trajectoryRequest.mapM (fun _ => e1Revision "--e1s-budget")
  let writer ← output1d output args "burgers" spatial "ssprk3" (muscl.map limiterName)
    w xs widths.isSome ["u"] (rows u0) cfl "fixed-from-initial-max-speed"
    ([("initial_condition", toJson "0.5 + sin(2*pi*x) sampled at cell centers")] ++
      if opts.weno then [("weno_epsilon", RunOutput.number 1e-6)] else [])
  let u ← match writer with
    | none => pure (run step steps u0)
    | some writer => do
      writer.sample 0 0 0 (rows u0) (some cfl) none
      let mut u := u0
      let mut e1 := if inScope then RunOutput.e1Status "ordinary-native" "no-budget-requested"
        else RunOutput.e1Status "out-of-scope" "requires-a-uniform-first-order-burgers-stage"
      let mut recorded := #[]
      for i in [:steps] do
        match trajectoryRequest, i, request, revision with
        | some b, _, _, _ =>
          let s := E1.SSPRK3.observe dx dt u ⟨b, b, b, b, b⟩
          if let (0, some budget, some rev) := (i, request, revision) then
            e1 ← e1Stage budget rev dx dt u s.first
          recorded := recorded.push s
          u := s.output
        | none, 0, some budget, some revision =>
          let first := eulerStepArray dx dt u
          e1 ← e1Stage budget revision dx dt u first
          -- Substitute the observed first stage into the existing Shu–Osher expression.
          u := axpby Scalar.third u Scalar.twoThirds
            (eulerStepArray dx dt (axpby Scalar.threeQuarters u Scalar.quarter (eulerStepArray dx dt first)))
        | _, _, _, _ => u := step u
        writer.sample (i+1) ((i+1).toFloat * dt) dt (rows u) (some cfl) (some cfl) (i+1 == steps)
      let e1s ← match trajectoryRevision with
        | some rev => e1sTrace rev dx radius u0 steps recorded
        | none => pure (RunOutput.e1Status "out-of-scope" "requires-uniform-first-order-burgers-ssprk3")
      writer.finish steps (steps.toFloat * dt) (e1 := e1) (e1s := e1s)
      pure u
  reportState "final  " u
  match widths with
  | none => IO.println s!"sum drift (final - initial) * dx = {sci ((sumArray u - sumArray u0) * dx)}"
  | some w => IO.println s!"integral drift = {sci (integral w u - integral w u0)}"
  if opts.dump then
    for v in u do IO.println (sci v)
  if u.any (fun v => !v.isFinite) then
    IO.eprintln "fv1d: non-finite final Burgers state"
    return 2
  return 0

private abbrev State := FV1D.EulerState Float

/-- Exact mean of the translated density wave, using the sine product form of the cosine difference. -/
private def densityWave (w xs : Array Float) (t : Float) : Array State :=
  let pi := 2 * Float.acos 0
  Array.zipWith (fun width x =>
    let rho := 1 + Float.sin (2 * pi * (x - 2 * t)) * (Float.sin (pi * width) / width) / 8
    FV1D.triple rho (2 * rho) (1 + 2 * rho)) w xs

private def components (u : State) : String := s!"{sci (u 0)} {sci (u 1)} {sci (u 2)}"

private def admissible (q : State) : Bool :=
  let p := FV1D.pressure 1 2 2 q
  (q 0).isFinite && (q 1).isFinite && (q 2).isFinite && q 0 > 0 && p.isFinite && p > 0

private def runEuler (n : Nat) (widths : Option (Array Float)) (scheme : Option FV1D.EulerReconstruction)
    (dump : Bool) (output : Option RunOutput.Options) (args : List String) : IO UInt32 := do
  let dx := 1 / n.toFloat
  let w := widths.getD (Array.replicate n dx)
  let xs := centers w
  let model := FV1D.euler (1 : Float) 2 2 Float.abs Float.sqrt max
  let minWidth := minArray w
  let finish := 0.125
  let store (q : State) : Vector Float 3 := #v[q 0, q 1, q 2]
  let mut cells := (densityWave w xs 0).map store
  let states (v : Array (Vector Float 3)) : Array State := v.map fun q k => q[k]
  let totals (v : Array State) : State := fun k => integral w (v.map (· k))
  IO.println s!"initial integrals = {components (totals (states cells))}"
  let rows := Array.map (fun q : State => [q 0, q 1, q 2])
  let spatial := match scheme with
    | none => "first-order"
    | some .minmod => "muscl"
    | some .weno => "weno-js5"
  let limiter := if spatial == "muscl" then some "minmod" else none
  let writer ← output1d output args "euler" spatial "forward-euler" limiter w xs widths.isSome
    ["density","x_momentum_density","total_energy_density"] (rows (states cells)) 0.4
    (if scheme.isSome then "adaptive-max-reconstructed-face-speed-clipped" else "adaptive-max-cell-speed-clipped")
    ([("gamma", toJson (2 : Nat)), ("benchmark", toJson "euler-density-wave"),
      ("target_time", RunOutput.number finish)] ++
      if spatial == "weno-js5" then [("weno_epsilon", RunOutput.number 1e-6)] else [])
  if let some writer := writer then
    writer.sample 0 0 0 (rows (states cells)) (some 0.4) none
  let mut t := 0.0
  let mut steps := 0
  while t < finish do
    let u := states cells
    let (dt?, advance, speed) : Option Float × (Float → Array State) × Float := match scheme with
      | none =>
        let step := match widths with
          | none => fun dt => FV1D.stepArray model 0.5 dx dt u
          | some ws => fun dt => FV1D.nonuniformStepArray model 0.5 dt ws u
        let speed := u.foldl (fun a q => max a (model.speed q q)) 0
        (some (min (finish - t) (0.4 * minWidth / speed)), step, speed)
      | some method =>
        let endpoints := Vector.ofFn (FV1D.eulerCell method 1e-6 admissible w u)
        let speeds := Array.ofFn fun i : Fin u.size => model.speed endpoints[i].2 endpoints[nextIdx i].1
        (reconstructedEulerDt? (finish - t) minWidth speeds,
          (fun dt => reconstructedStep model 0.5 dt w u (fun i => endpoints[i])),
          if writer.isSome then maxArray speeds else 0)
    let some dt := dt? | do
      IO.eprintln "fv1d: invalid reconstructed Euler face speed"
      return 2
    if !dt.isFinite || t + dt <= t then
      IO.eprintln "fv1d: Euler timestep cannot advance time"
      return 2
    -- Evaluate the three components now so later steps do not repeatedly evaluate old states.
    cells := (advance dt).map store
    if cells.any (fun q => !admissible (fun k => q[k])) then
      IO.eprintln "fv1d: Euler step produced a non-finite or inadmissible state"
      return 2
    t := t + dt
    steps := steps + 1
    if let some writer := writer then
      writer.sample steps t dt (rows (states cells)) (some 0.4) (some (dt * speed / minWidth)) (t >= finish)
  let u := states cells
  let exact := densityWave w xs t
  if let some writer := writer then writer.finish steps t (some (rows exact))
  let errors : State := fun k => integral w (Array.zipWith (fun q ref => Float.abs (q k - ref k)) u exact)
  let reconstruction := match scheme with
    | none => ""
    | some .minmod => " / MUSCL-minmod"
    | some .weno => " / WENO-JS5"
  IO.println s!"Euler Rusanov{reconstruction} / Forward Euler  N = {n}  steps = {steps}  time = {sci t}"
  IO.println s!"final integrals = {components (totals u)}"
  IO.println s!"L1 errors = {components errors}"
  if dump then
    for q in u do IO.println (components q)
  return 0

private def certificatesOutOfScope : List (String × Json) :=
  RunOutput.e1Status "out-of-scope" "requires-uniform-first-order-burgers-ssprk3"

private structure Certificates (S : Type) where
  observe : SavedStep S → IO Unit := fun _ => pure ()
  finish : Nat → IO (List (String × Json) × List (String × Json)) :=
    fun _ => pure (certificatesOutOfScope, certificatesOutOfScope)

private def burgersCertificates (eligible : Bool) (output : Option RunOutput.Options)
    (dx radius : Float) (initial : Array Float) : IO (Certificates Float) := do
  if !eligible then return {}
  let request := output.bind (·.e1Budget)
  let trajectory := output.bind (·.e1sBudget)
  let revision ← request.mapM (fun _ => e1Revision "--e1-budget")
  let trajectoryRevision ← trajectory.mapM (fun _ => e1Revision "--e1s-budget")
  let stage ← IO.mkRef (RunOutput.e1Status "ordinary-native" "no-budget-requested")
  let trace ← IO.mkRef (#[] : Array E1.SSPRK3.Step)
  return {
    observe := fun saved => do
      let record := trajectory.map fun b => E1.SSPRK3.observe dx saved.dt saved.input ⟨b, b, b, b, b⟩
      if let some observed := record then
        trace.modify (·.push observed)
      if let (1, some budget, some rev) := (saved.number, request, revision) then
        let first := match record with
          | some observed => observed.first
          | none => burgersStep .firstOrder .forwardEuler (.uniform dx) saved.dt saved.input
        stage.set (← e1Stage budget rev dx saved.dt saved.input first)
    finish := fun steps => do
      let complete ← match trajectoryRevision with
        | some rev => e1sTrace rev dx radius initial steps (← trace.get)
        | none => pure certificatesOutOfScope
      return (← stage.get, complete)
  }

private def driveUnified {S : Type} (model : FV1DDriver.Model) (physics : Physics S)
    (initial : Array S) (columns : List String) (row : S → List Float)
    (reference : Float → Option (Array (List Float))) (certificates : Certificates S)
    (r : FV1D.ReconstructionOption Float) (mesh : FV1D.MeshOption Float) (w xs : Array Float)
    (explicitWidths dump : Bool) (options : NumericalOptions) (output : Option RunOutput.Options)
    (args : List String) : IO UInt32 := do
  let h := minArray w
  let plan ← match planRun options h physics initial with
    | .ok plan => pure plan
    | .error msg =>
      IO.eprintln s!"fv1d: {msg}"
      return 2
  let (spatial, limiter, epsilon) := match r with
    | .firstOrder => ("first-order", none, none)
    | .muscl l => ("muscl", some (limiterName l), none)
    | .wenoJS5 e => ("weno-js5", none, some e)
  let rows := Array.map row
  let (modelName, modelParameters) := match model with
    | .burgers => ("burgers", [("initial_condition", toJson "0.5 + sin(2*pi*x) sampled at cell centers")])
    | .euler => ("euler", [("gamma", toJson (2 : Nat)), ("benchmark", toJson "euler-density-wave")])
  let target := options.schedule.target.elim Json.null RunOutput.number
  let writer ← output1d output args modelName spatial (integratorName options.integrator) limiter
    w xs explicitWidths columns (rows initial) options.cfl options.schedule.name
    (modelParameters ++ [("cfl", RunOutput.number options.cfl), ("final_time", target), ("steps_planned", toJson plan.count),
      ("reconstruction", toJson spatial), ("limiter", toJson limiter),
      ("weno_epsilon", epsilon.elim Json.null RunOutput.number)])
    [("exact_real_refinement", toJson (refinementIds model r options.integrator mesh))]
  if let some writer := writer then
    writer.sample 0 0 0 (rows initial) (some options.cfl) none
    writer.diagnostics.flush
  let result ← evolve physics options plan h initial fun saved => do
    certificates.observe saved
    if let some writer := writer then
      writer.sample saved.number saved.time saved.dt (rows saved.output)
        (some options.cfl) (some saved.cfl) saved.final
      writer.diagnostics.flush
  let (steps, time, final) ← match result with
    | .ok values => pure values
    | .error msg =>
      IO.eprintln s!"fv1d: {msg}"
      return 2
  if let some writer := writer then
    let (e1, e1s) ← certificates.finish steps
    writer.finish steps time (reference time) e1 e1s
  let scheme := limiter.elim spatial (fun name => s!"muscl({name})")
  IO.println s!"{modelName} Rusanov / {scheme} / {integratorName options.integrator}  N = {w.size}  steps = {steps}  time = {sci time}"
  if dump then
    for q in final do IO.println (String.intercalate " " ((row q).map sci))
  return 0

private def runUnified (model : FV1DDriver.Model) (n : Nat) (widths : Option (Array Float))
    (opts : Opts) (options : NumericalOptions) (output : Option RunOutput.Options)
    (args : List String) : IO UInt32 := do
  let dx := 1 / n.toFloat
  let mesh : FV1D.MeshOption Float := widths.elim (.uniform dx) .explicit
  let w := mesh.toWidths n
  let r : FV1D.ReconstructionOption Float := if opts.weno then .wenoJS5 1e-6 else
    match opts.limiter with
    | some l => .muscl l
    | none => if opts.muscl then .muscl .none else .firstOrder
  match model with
  | .burgers =>
    let initial := burgersInitial n dx widths
    let xs := match widths with
      | some _ => centers w
      | none => Array.ofFn fun i : Fin n => (i.val.toFloat + 0.5) * dx
    let eligible := match r, options.integrator, mesh with
      | .firstOrder, .ssprk3, .uniform _ => options.schedule.isFixed
      | _, _, _ => false
    let radius := if eligible && (output.bind (·.e1sBudget)).isSome then
      (burgersRadius r mesh initial).toOption.map Prod.fst |>.getD 0
      else 0
    let certificates ← burgersCertificates eligible output dx radius initial
    let physics : Physics Float := ⟨Float.isFinite, "non-finite Burgers state", burgersRadius r mesh,
      burgersStageFE r mesh n, axpby, burgersStep r options.integrator mesh⟩
    driveUnified model physics initial ["u"] (fun q => [q]) (fun _ => none)
      certificates r mesh w xs widths.isSome opts.dump options output args
  | .euler =>
    let xs := centers w
    let rows (q : State) := [q 0, q 1, q 2]
    let step (dt : Float) (u : Array State) :=
      -- As in legacy Euler, store the three values before converting back to a callable state.
      let cells := (eulerStep r options.integrator mesh 2 Float.sqrt admissible dt u).map
        (fun q : State => (#v[q 0, q 1, q 2] : Vector Float 3))
      cells.map fun q k => q[k]
    let physics : Physics State := ⟨admissible, "inadmissible Euler state", eulerRadius r mesh admissible,
      eulerForwardEuler r mesh 2 Float.sqrt admissible, eulerBlend, step⟩
    driveUnified model physics (densityWave w xs 0) ["density","x_momentum_density","total_energy_density"]
      rows (fun t => some ((densityWave w xs t).map rows)) {} r mesh w xs widths.isSome opts.dump options output args

def main (args : List String) : IO UInt32 := do
  let bad (msg : String) : IO UInt32 := do
    IO.eprintln s!"fv1d: {msg}\n{usageFV}"
    return 1
  let (args, output) ← match RunOutput.parse args with
    | .ok result => pure result
    | .error e => return ← bad e
  let (spatialArgs, numerical) ← match splitOptions args with
    | .ok value => pure value
    | .error e => return ← bad e
  let "--model" :: model :: rest := spatialArgs | return ← bad "select a model"
  if model != "burgers" && model != "euler" then return ← bad s!"unknown model '{model}'"
  let opts ← match parseArgs rest {} with
    | .ok value => pure value
    | .error e => return ← bad e
  let pos := opts.pos
  if numerical.isSome && pos.length != 1 then
    return ← bad "unified mode takes exactly one positional argument N"
  let some n := pos[0]?.elim (some (if model == "burgers" then 200 else 4)) String.toNat?
    | return ← bad "N must be a positive integer"
  if n == 0 then return ← bad "N must be positive"
  let widths ← match opts.widths.mapM (parseWidths n) with
    | .ok value => pure value
    | .error e => return ← bad e
  if opts.weno && (opts.muscl || opts.limiter.isSome) then return ← bad "choose WENO or MUSCL with a limiter"
  if let some numerical := numerical then
    return ← runUnified (if model == "burgers" then .burgers else .euler) n widths
      opts numerical output args
  if model == "euler" then
    if opts.limiter.any (· != .minmod) then return ← bad "Euler MUSCL supports the minmod limiter"
    let scheme := if opts.weno then some FV1D.EulerReconstruction.weno
      else if opts.muscl || opts.limiter.isSome then some .minmod else none
    if pos.length > 1 then return ← bad "Euler takes only the cell count"
    return ← runEuler n widths scheme opts.dump output args
  if pos.length > 3 then return ← bad "too many Burgers arguments"
  let some steps := pos[1]?.elim (some 200) String.toNat? | return ← bad "steps must be a nonnegative integer"
  let some cfl := pos[2]?.elim (some 0.4) parseFloat? | return ← bad "cfl must be an unsigned decimal"
  if !cfl.isFinite then return ← bad "cfl must be finite"
  runBurgers n steps cfl opts widths output args
