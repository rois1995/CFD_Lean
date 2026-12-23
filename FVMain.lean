import CFDLean.Exec.FV.Contracts.EulerFace.Driver
import CFDLean.Exec.FV.Contracts.EulerBoundary.Driver
import CFDLean.Exec.FV.Contracts.EulerHO.Driver
import RunOutput
import CFDLean.Exec.FV.Contracts.RunManifest
import CFDLean.Exec.FV.Contracts.HighOrderBinary64.Native
import CFDLean.Exec.E1.SharedSSPRK3
import CFDLean.Exec.E1.IntervalLimiter
import CFDLean.Exec.E1.SharedIntervalLimiter
import CFDLean.Exec.E1.EulerIntervalTrajectory
import CFDLean.Exec.FV.Contracts.Multidimensional.NativeCapture
import CFDLean.Exec.FV.Contracts.LongHorizon.NativeRun
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerLineFaces
import FV1DUnifiedDriver
import CaseFile

open CFDLean.Exec Lean
open FV1DDriver
open CFDLean.Exec.FV1D (burgersStep)

private def usageFV : String :=
  "usage: fv1d --case FILE [--cells N] [--snapshot-every K] [--dump] [--output DIR] \
          [--e1-budget NUM/DEN] [--e1s-budget NUM/DEN] [--e1i-budget NUM/DEN --e1i-width NUM/DEN]\n" ++
  "          [--e1e-budget NUM/DEN --e1e-width NUM/DEN] [--md64-trace FILE | --md64-timesteps FILE]"

private def integral (w u : Array Float) : Float := (Array.zipWith (· * ·) w u).sum

private def output1d (output : Option RunOutput.Options) (args : List String)
    (model flux spatial integrator : String) (limiter : Option String) (widths xs : Array Float)
    (meshKind : String) (components : List String) (initial : Array (List Float))
    (cfl : Float) (policy : String) (parameters : List (String × Json))
    (extra : List (String × Json) := []) : IO (Option RunOutput.Writer) :=
  output.mapM fun options => RunOutput.start options
    (Array.zipWith (fun w x => { x := x, measure := w }) widths xs) components initial ([
      ("executable", toJson "fv1d"), ("model", toJson model), ("flux", toJson flux),
      ("reconstruction", toJson spatial), ("time_integrator", toJson integrator),
      ("limiter", toJson limiter), ("arguments", toJson args), ("cfl_limit", RunOutput.number cfl),
      ("timestep_policy", toJson policy), ("parameters", Json.mkObj parameters),
      ("mesh", Json.mkObj [("dimension", toJson (1 : Nat)), ("cells", toJson widths.size),
        ("kind", toJson meshKind),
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
  let accepted := E1.sharedCheckStep dx dt u budget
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
  let bounds := E1.SSPRK3.sharedCheckTrace dx radius initial steps coefficients traceSteps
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

private abbrev State := FV1D.EulerState Float

private def admissibleWith (γ : Float) (q : State) : Bool :=
  let p := FV1D.pressure 1 2 γ q
  (q 0).isFinite && (q 1).isFinite && (q 2).isFinite && q 0 > 0 && p.isFinite && p > 0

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
      let record := trajectory.map fun b => E1.SSPRK3.observeShared dx saved.dt saved.input ⟨b, b, b, b, b⟩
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

open E1.Interval in
private def e1iReason : Failure → String
  | .invalidParameters => "invalid-parameters"
  | .nonfinite => "nonfinite"
  | .shape => "shape"
  | .resourceLimit => "resource-limit"
  | .undefinedDivision => "undefined-division"
  | .endpointLimit => "endpoint-limit"
  | .wordBinding => "word-binding"
  | .widthBudget => "width-budget"
  | .errorBudget => "error-budget"
  | .undecidedSign => "undecided-sign"

private structure IntervalEvidence where
  observe : Float → Array (List Float) → IO Unit
  finish : Nat → IO (String × Json)

open E1.Interval in
private def intervalEvidence (request : RunOutput.IntervalLimits) (burgers : Bool)
    (r : FV1D.ReconstructionOption Float) (mesh : FV1D.MeshOption Float) (method : FV1D.TimeIntegrator)
    (modelName spatial meshKind : String) (limiter : Option String)
    (widths : Array Float) (initialRows : Array (List Float)) : IO IntervalEvidence := do
  let scopeReason := musclScopeReason burgers r mesh
  let revision ← if scopeReason.isNone then some <$> e1Revision "--e1i-budget"
    else IO.getEnv "CFDLEAN_REVISION"
  let executable ← IO.appPath
  let executableHash ← sha256 #["--zero", "--", executable.toString]
  let n := widths.size
  let capacity := if n ≤ 4096 then min 256 (262144 / n) else 0
  let trace ← IO.mkRef (#[] : Array Step)
  let flatten (rows : Array (List Float)) := rows.flatMap List.toArray
  let wordArray (u : Array Float) := toJson (u.map binary64Word)
  let initial := if capacity > 0 then flatten initialRows else #[]
  return {
    observe := fun dt output => trace.modify fun saved =>
      if saved.size < capacity then saved.push ⟨dt, flatten output⟩ else saved
    finish := fun count => do
      let saved : Array Step ← trace.get
      let limits : Limits := ⟨request.width, request.error⟩
      let rejection := fun (e : Rejection) =>
        ("rejected", some (e1iReason e.reason), some e.step, none, none)
      let (status, reason, failed, maxWidth, maxBound) :=
        match scopeReason, r, mesh with
        | none, .muscl L, .uniform dx =>
          let result : Except Rejection (List Summary) :=
            if capacity = 0 || count > capacity then .error ⟨.resourceLimit, 0⟩
            else checkDirectMuscl L method count limits dx initial saved
          match result with
          | .error e => rejection e
          | .ok summary =>
            let widest := summary.foldl (fun w (report : Summary) => max w report.width) 0
            let largest := summary.foldl (fun b (report : Summary) => max b report.error) 0
            ("accepted", none, none, some (toString widest), some (toString largest))
        | other, _, _ => ("out-of-scope", other, none, none, none)
      let steps := saved.map fun (s : Step) => Json.mkObj
        [("dt_word", toJson (binary64Word s.dt)), ("output_words", wordArray s.output)]
      return ("interval_trajectory_certification", Json.mkObj [
        ("schema_version", toJson (1 : Nat)), ("contract", toJson "E1I-M"),
        ("contract_revision", toJson "7b178be0a229b460597a247526608ed09c5519dd"),
        ("claimed_build_revision", toJson revision), ("executable_sha256", toJson executableHash),
        ("lean_toolchain", toJson Lean.versionString), ("precision", toJson musclPrecision),
        ("model", toJson modelName), ("reconstruction", toJson spatial), ("limiter", toJson limiter),
        ("integrator", toJson (integratorName method)), ("mesh", toJson meshKind),
        ("width_budget", toJson (toString request.width)), ("error_budget", toJson (toString request.error)),
        ("status", toJson status), ("reason", toJson reason), ("failing_prefix", toJson failed),
        ("maximum_width", toJson maxWidth), ("maximum_bound", toJson maxBound),
        ("initial_words", wordArray initial), ("width_words", wordArray widths),
        ("word_encoding", toJson "decimal strings of unsigned binary64 words in cell and component order"),
        ("steps", toJson count), ("trace", toJson steps),
        ("trust_assumptions", toJson [
          "Faithful compiled kernel and checker execution and agreement of native Float with Float.Model.",
          "Faithful binary64 word recovery and accurate build provenance."])])
  }

open E1.Interval in
private def eulerIntervalEvidence (request : RunOutput.IntervalLimits) (gamma : Option Float)
    (r : FV1D.ReconstructionOption Float) (mesh : FV1D.MeshOption Float) (options : NumericalOptions)
    (modelName spatial meshKind : String) (n : Nat) (initialRows : Array (List Float)) :
    IO IntervalEvidence := do
  let scopeReason := eulerScopeReason gamma.isSome r mesh options.integrator
  let revision ← if scopeReason.isNone then some <$> e1Revision "--e1e-budget"
    else IO.getEnv "CFDLEAN_REVISION"
  let executable ← IO.appPath
  let executableHash ← sha256 #["--zero", "--", executable.toString]
  let dx := match mesh with | .uniform dx => some dx | .explicit _ => none
  let capacity := if n ≤ 1024 then min 256 (262144 / (3 * n)) else 0
  let trace ← IO.mkRef (#[] : Array Step)
  let flatten (rows : Array (List Float)) := rows.flatMap List.toArray
  let wordArray (u : Array Float) := toJson (u.map binary64Word)
  let initial := if capacity > 0 then flatten initialRows else #[]
  return {
    observe := fun dt output => trace.modify fun saved =>
      if saved.size < capacity then saved.push ⟨dt, flatten output⟩ else saved
    finish := fun count => do
      let saved : Array Step ← trace.get
      let limits : Limits := ⟨request.width, request.error⟩
      let (status, reason, failed, maxWidth, maxBound) :=
        match scopeReason, gamma, dx with
        | none, some g, some x =>
          let method : Method := match options.integrator with
            | .forwardEuler => .forwardEuler
            | _ => .ssprk3
          let result : Except Rejection (List Summary) :=
            if capacity = 0 || count > capacity then .error (Rejection.mk .resourceLimit 0)
            else checkSharedEuler method count limits ⟨x, g, options.cfl, options.cflMax⟩ initial saved
          match result with
          | .error e => ("rejected", some (e1iReason e.reason), some e.step, none, none)
          | .ok summary =>
            let widest := summary.foldl (fun w (report : Summary) => max w report.width) 0
            let largest := summary.foldl (fun b (report : Summary) => max b report.error) 0
            ("accepted", none, none, some (toString widest), some (toString largest))
        | other, _, _ => ("out-of-scope", other, none, none, none)
      let steps := saved.map fun (s : Step) => Json.mkObj
        [("dt_word", toJson (binary64Word s.dt)), ("output_words", wordArray s.output)]
      return ("euler_interval_trajectory_certification", Json.mkObj [
        ("schema_version", toJson (1 : Nat)), ("contract", toJson "E1E"),
        ("contract_revision", toJson "aff45e8749c0068c22e80e5b5c8e348fff3dad29"),
        ("claimed_build_revision", toJson revision), ("executable_sha256", toJson executableHash),
        ("lean_toolchain", toJson Lean.versionString), ("precision", toJson eulerPrecision),
        ("model", toJson modelName), ("reconstruction", toJson spatial),
        ("integrator", toJson (integratorName options.integrator)), ("mesh", toJson meshKind),
        ("density_margin", toJson (toString eulerMargin)), ("pressure_margin", toJson (toString eulerMargin)),
        ("dx_margin", toJson (toString eulerMargin)),
        ("width_budget", toJson (toString request.width)), ("error_budget", toJson (toString request.error)),
        ("gamma_word", toJson (gamma.map binary64Word)), ("dx_word", toJson (dx.map binary64Word)),
        ("cfl_word", toJson (binary64Word options.cfl)), ("cfl_max_word", toJson (binary64Word options.cflMax)),
        ("status", toJson status), ("reason", toJson reason), ("failing_prefix", toJson failed),
        ("maximum_width", toJson maxWidth), ("maximum_bound", toJson maxBound),
        ("initial_words", wordArray initial), ("steps", toJson count), ("trace", toJson steps),
        ("word_encoding", toJson "decimal strings of unsigned binary64 words in cell and component order"),
        ("trust_assumptions", toJson [
          "Faithful compiled kernel and checker execution and agreement of native Float with Float.Model.",
          "Faithful binary64 word recovery and accurate build provenance."])])
  }

private def caseSourceDigest (extra : List (String × Json)) : Option String := do
  let content ← (extra.find? (fun field => field.1 == "case")).map Prod.snd
  (content.getObjValAs? String "sha256").toOption

open FV.Contracts.Certification in
private def unavailableGuarantees (reason : String) (claims : List String)
    (request : Option GuaranteeRequest) (caseSha256 : Option String) : Json :=
  let verdict := Json.mkObj (RunOutput.e1Status "unavailable" reason)
  let methods := request.elim [] fun r =>
    let legacy := [(Family.burgersDyadic.key, r.burgers.isSome), (Family.musclDyadic.key, r.muscl.isSome),
      (Family.eulerDyadic.key, r.euler.isSome), (Family.burgersShadow.key, r.shadow.isSome),
      ("a-priori", r.aPriori.isSome)].filterMap fun (method, selected) =>
        if selected then some (method, verdict) else none
    let extension := r.highOrder.toList.map fun _ => (highOrderRequestKey,
      FV.Contracts.HighOrderBinary64.unavailable ⟨r.digest, caseSha256, none, none, none, none, none, none⟩ reason)
    legacy ++ extension
  let real := Json.mkObj [("arithmetic", "exact-real"), ("disposition", "conditional"),
    ("legacy_refinement_ids", toJson ([] : List String)), ("refinement_ids", toJson claims),
    ("statements", toJson ([] : List Json))]
  Json.mkObj ([("schema_version", toJson (1 : Nat)), ("exact_real", real),
    ("qualified_methods", toJson ([] : List Json)), ("legacy", Json.mkObj []),
    ("request", toJson (request.map (·.source))), ("request_sha256", toJson (request.map (·.digest))),
    ("replay", .null), ("results", Json.mkObj methods)] ++ RunOutput.e1Status "unavailable" reason)

/-- Model parameters and manifest additions supplied by the case file. -/
private structure RunSetup where
  modelParameters : List (String × Json)
  meshKind : String
  gamma : Option Float := none
  extra : List (String × Json) := []
  /-- Print L1 errors against the reference at the final time. -/
  errors : Bool := false
  burgers : Bool := false
  flux : String := "rusanov"
  fluxDisplay : String := "Rusanov"
  limiterLabel : Option String := none
  certificateUnavailable : Option String := none
  invariantDomain : Option CaseFile.InvariantDomain := none
  nativeTrace : Option FV.Contracts.Multidimensional.NativeCapture.Request := none
  f6 : Option (FV.Contracts.LongHorizon.CaseSettings × FV.Contracts.LongHorizon.Command) := none
  shockMetadata : Option Json := none

private def driveUnified {S : Type} (model : FV1DDriver.Model) (physics : Physics S)
    (initial : Array S) (columns : List String) (row : S → List Float)
    (reference : Float → Except String (Option (Array (List Float)))) (certificates : Certificates S)
    (r : FV1D.ReconstructionOption Float) (mesh : FV1D.MeshOption Float) (w xs : Array Float)
    (setup : RunSetup) (dump : Bool) (options : NumericalOptions) (output : Option RunOutput.Options)
    (args : List String) (path : FV.Contracts.Certification.Path) (legacyEligible : Bool)
    (request : Option FV.Contracts.Certification.GuaranteeRequest)
    (nativeBranches : Array S → Except String Json := fun _ => .ok .null) : IO UInt32 := do
  let h := if setup.flux == "hll" || setup.invariantDomain.isSome then 1 else minArray w
  if let some (settings, command) := setup.f6 then
    let some digest := caseSourceDigest setup.extra | return ← FV.Contracts.LongHorizon.rejectNative "case-identity"
    let word := CaseFile.word
    let modelName := match model with
      | .burgers => "burgers"
      | .euler => "euler"
      | .advection => "advection"
    let reconstruction := match r with
      | .firstOrder => "first-order"
      | .muscl .vanLeer => "muscl"
      | .wenoJS5 _ => "weno-js5"
      | _ => "unsupported"
    let epsilon := match r with | .wenoJS5 e => some (word e) | _ => none
    let metadata := Json.mkObj [
      ("driver", toJson "fv1d"), ("model", toJson modelName), ("flux", toJson setup.flux),
      ("reconstruction", toJson reconstruction), ("width_words", toJson (w.map word)),
      ("gamma_word", toJson (setup.gamma.map word)), ("weno_epsilon_word", toJson epsilon),
      ("components", toJson columns), ("n", toJson w.size), ("geometry", toJson setup.meshKind),
      ("cfl_max_word", toJson (word options.cflMax))]
    let metadata := match setup.shockMetadata with
      | none => metadata
      | some shock => metadata.setObjVal! "pde_benchmark" shock
    return ← FV.Contracts.LongHorizon.runCaptureCommand
      ⟨physics, options, h, initial, row, nativeBranches, none, digest, metadata⟩ settings command
  let plan ← match planRun options h physics initial with
    | .ok plan => pure plan
    | .error msg =>
      IO.eprintln s!"fv1d: {msg.replace "--final-time" "time.final_time"}"
      return 2
  -- The final time is known once the run is planned: check the reference there before creating any output.
  let plannedFinal := match options.schedule, plan.dt with
    | .fixedSteps k, some dt => k.toFloat * dt
    | .fixedTime t, _ | .adaptive t, _ => t
    | .fixedSteps _, none => 0
  if let .error msg := reference plannedFinal then
    IO.eprintln s!"fv1d: {msg} (at the planned final time {sci plannedFinal})"
    return 1
  let (spatial, limiter, epsilon) := match r with
    | .firstOrder => ("first-order", none, none)
    | .muscl l => ("muscl", some (limiterName l), none)
    | .wenoJS5 e => ("weno-js5", none, some e)
  let limiterLabel := setup.limiterLabel.or limiter
  let claims := if let some selection := setup.invariantDomain then selection.claims
    else if setup.flux == "hll" then burgersHLLClaims
    else if setup.limiterLabel.isSome then [] else refinementIds model r options.integrator mesh
  let rows := Array.map row
  let modelName := match model with
    | .burgers => "burgers"
    | .euler => "euler"
    | .advection => "advection"
  let certificateOutput := if setup.certificateUnavailable.isSome then none else output
  let interval ← (certificateOutput.bind (·.interval)).mapM fun request =>
    intervalEvidence request setup.burgers r mesh options.integrator modelName spatial setup.meshKind limiter w (rows initial)
  let eulerInterval ← (certificateOutput.bind (·.eulerInterval)).mapM fun request =>
    eulerIntervalEvidence request setup.gamma r mesh options modelName spatial setup.meshKind w.size (rows initial)
  let guarantees ← certificateOutput.mapM fun _ => do
    let provenance ← request.mapM fun _ => do
      let revision ← e1Revision "--guarantees"
      let executable ← IO.appPath
      return (revision, ← sha256 #["--zero", "--", executable.toString])
    FV.Contracts.Certification.collectGuarantees path request w.size plan.count options.cfl options.cflMax initial row provenance
  let caseSha256 := caseSourceDigest setup.extra
  let capture ← setup.nativeTrace.mapM fun recording =>
    let word := CaseFile.word
    FV.Contracts.Multidimensional.NativeCapture.start recording physics h row initial [
      ("driver", toJson "fv1d"), ("model", toJson modelName), ("flux", toJson setup.flux),
      ("reconstruction", toJson spatial), ("limiter", toJson limiterLabel),
      ("integrator", toJson (integratorName options.integrator)), ("timestep_policy", toJson options.schedule.name),
      ("guard", toJson "fv1d-observeLegacyCfl"), ("prepared", toJson false),
      ("components", toJson columns), ("n", toJson w.size), ("geometry", toJson setup.meshKind),
      ("width_words", toJson (w.map word)), ("gamma_word", toJson (setup.gamma.map word)),
      ("weno_epsilon_word", toJson (epsilon.map word)), ("case_sha256", toJson caseSha256),
      ("target_word", toJson (options.schedule.target.map word)), ("cfl_word", toJson (word options.cfl)),
      ("cfl_max_word", toJson (word options.cflMax))] nativeBranches
  let highOrder ← (certificateOutput.bind fun _ => request).bind (fun request =>
    request.highOrder.map (fun entry => (request, entry))) |>.mapM fun (request, entry) =>
      FV.Contracts.HighOrderBinary64.collectNative path request entry caseSha256 w.size plan.count
        (fun _ => (rows initial).flatMap (·.toArray))
  let target := options.schedule.target.elim Json.null RunOutput.number
  let writer ← output1d output args modelName setup.flux spatial (integratorName options.integrator) limiterLabel
    w xs setup.meshKind columns (rows initial) options.cfl options.schedule.name
    (setup.modelParameters ++ [("cfl", RunOutput.number options.cfl),
      ("cfl_max", RunOutput.number options.cflMax), ("final_time", target), ("steps_planned", toJson plan.count),
      ("reconstruction", toJson spatial), ("limiter", toJson limiterLabel),
      ("weno_epsilon", epsilon.elim Json.null RunOutput.number)])
    ([("exact_real_refinement", toJson claims)] ++ setup.extra ++
      setup.invariantDomain.toList.map (fun mode => ("invariant_domain", toJson mode.mode)))
  if let some writer := writer then
    writer.sample 0 0 0 (rows initial) (some options.cfl) none
    writer.diagnostics.flush
  let result ← evolve physics options plan h initial fun saved => do
    if let some trace := capture then trace.observe saved
    certificates.observe saved
    if let some collector := guarantees then collector.observe saved
    if let some collector := highOrder then
      if saved.number ≤ collector.capacity then
        let pack := fun values => (rows values).flatMap (·.toArray)
        collector.observe ⟨saved.number, saved.time, saved.dt, saved.cfl, saved.final, pack saved.input, pack saved.output⟩
    if let some evidence := interval then evidence.observe saved.dt (rows saved.output)
    if let some evidence := eulerInterval then evidence.observe saved.dt (rows saved.output)
    if let some writer := writer then
      writer.sample saved.number saved.time saved.dt (rows saved.output)
        (some options.cfl) (some saved.cfl) saved.final
      writer.diagnostics.flush
  let (steps, time, final, summary) ← match result with
    | .ok values => pure values
    | .error msg =>
      IO.eprintln s!"fv1d: {msg}"
      return 2
  if let some trace := capture then
    try trace.finish steps time final catch err =>
      IO.eprintln s!"fv1d: {err}"
      return 2
  let exact ← match reference time with
    | .ok values => pure values
    | .error msg =>
      IO.eprintln s!"fv1d: {msg}"
      return 2
  if let some writer := writer then
    let (e1, e1s) ← certificates.finish steps
    let evidence ← interval.mapM (·.finish steps)
    let eulerEvidence ← eulerInterval.mapM (·.finish steps)
    let runSummary := Json.mkObj ([("max_stage_cfl", RunOutput.number summary.maximum),
      ("stage_cfl_above_planned", toJson summary.abovePlanned)] ++
      setup.invariantDomain.toList.flatMap (fun _ => [("scaled_cell_stages", toJson summary.scaledCells),
        ("muscl_limited_cell_stages", toJson summary.limitedCells)]))
    let guaranteed ← guarantees.mapM fun collector => do
      let legacy := FV.Contracts.Certification.legacyReferences legacyEligible writer.options.e1sBudget.isSome
        e1 e1s evidence eulerEvidence
      let result ← collector.finish steps legacy
      let extension ← highOrder.mapM (·.finish steps)
      return ("guarantees", extension.elim result (FV.Contracts.HighOrderBinary64.appendResult result))
    let unavailable := setup.certificateUnavailable.toList.flatMap fun reason =>
      let verdict := Json.mkObj (RunOutput.e1Status "unavailable" reason)
      [("guarantees", unavailableGuarantees reason claims request caseSha256)] ++
        (writer.options.interval.toList.map fun _ => ("interval_trajectory_certification", verdict)) ++
        (writer.options.eulerInterval.toList.map fun _ => ("euler_interval_trajectory_certification", verdict))
    { writer with metadata := writer.metadata ++ [("run_summary", runSummary)] ++ evidence.toList ++
      eulerEvidence.toList ++ guaranteed.toList ++ unavailable
      }.finish steps time exact e1 e1s
  if summary.abovePlanned > 0 then
    IO.eprintln (s!"fv1d: warning: stage CFL exceeded the planned {sci options.cfl} " ++
      s!"at {summary.abovePlanned} FE inputs (max {sci summary.maximum}, cfl-max {sci options.cflMax})")
  let scheme := limiterLabel.elim spatial (fun name => s!"muscl({name})")
  IO.println s!"{modelName} {setup.fluxDisplay} / {scheme} / {integratorName options.integrator}  N = {w.size}  steps = {steps}  time = {sci time}"
  if let (true, some ref) := (setup.errors, exact) then
    let errors := (List.range columns.length).map fun k =>
      integral w (Array.zipWith (fun q e => Float.abs ((row q)[k]! - e[k]!)) final ref)
    IO.println s!"L1 errors = {String.intercalate " " (errors.map sci)}"
  if dump then
    for q in final do IO.println (String.intercalate " " ((row q).map sci))
  return 0

/-- E1/E1S eligibility: Burgers, first order, SSPRK3, uniform mesh, fixed policy. -/
private def burgersEligible (r : FV1D.ReconstructionOption Float) (options : NumericalOptions)
    (mesh : FV1D.MeshOption Float) : Bool :=
  match r, options.integrator, mesh with
  | .firstOrder, .ssprk3, .uniform _ =>
    match options.schedule with
    | .fixedSteps 0 => false
    | s => s.isFixed
  | _, _, _ => false

private def eulerColumns : List String := ["density","x_momentum_density","total_energy_density"]

private def retiredOptions : List (String × String) :=
  [("--model", "model.name"), ("--integrator", "time.integrator"), ("--cfl", "time.cfl"),
   ("--cfl-max", "time.cfl_max"), ("--timestep", "time.policy"), ("--final-time", "time.final_time"),
   ("--steps", "time.steps"), ("--muscl", "scheme.reconstruction"),
   ("--limiter", "scheme.reconstruction and scheme.limiter"),
   ("--weno", "scheme.reconstruction"), ("--widths", "mesh.grading")]

private def parseCaseArgs : List String → Option String → Option Nat → Bool →
    Except String (String × Option Nat × Bool)
  | [], some file, cells, dump => .ok (file, cells, dump)
  | [], none, _, _ => .error "--case needs a file"
  | "--case" :: file :: rest, none, cells, dump =>
    if file.startsWith "--" then .error "--case needs a file" else parseCaseArgs rest (some file) cells dump
  | ["--case"], _, _, _ => .error "--case needs a file"
  | "--case" :: _, some _, _, _ => .error "specify --case only once"
  | "--cells" :: value :: rest, file, none, dump => match value.toNat? with
    | some (n+1) =>
      if n + 1 > CaseFile.maxCells then .error s!"--cells must be at most {CaseFile.maxCells}"
      else parseCaseArgs rest file (some (n+1)) dump
    | _ => .error "--cells needs an integer >= 1"
  | ["--cells"], _, _, _ => .error "--cells needs an integer >= 1"
  | "--cells" :: _, _, some _, _ => .error "specify --cells only once"
  | "--dump" :: rest, file, cells, _ => parseCaseArgs rest file cells true
  | arg :: _, _, _, _ =>
    let flag := (arg.splitOn "=").headD arg
    if let some key := retiredOptions.lookup flag then
      .error s!"{flag} was retired; set {key} in the case file (docs/guides/case-files.md)"
    else if arg.startsWith "--" then .error s!"unknown option {arg}"
    else .error (s!"positional argument '{arg}' was retired; set model.name, mesh.cells, time.steps " ++
      "and time.cfl in the case file (docs/guides/case-files.md)")

private def wordsSha256 (words : Array String) : String :=
  CaseFile.Sha256.hash (toJson words).compress.toUTF8

/-- Run a resolved case through the unified interface. The case was validated before this call. -/
private def runCase (path : String) (bytes : ByteArray) (content : Json) (res : CaseFile.Resolved)
    (cellsOverride snapshotOverride : Option Nat) (dump : Bool) (output : Option RunOutput.Options)
    (args : List String) (request : Option FV.Contracts.Certification.GuaranteeRequest)
    (nativeTrace : Option FV.Contracts.Multidimensional.NativeCapture.Request)
    (f6 : Option (FV.Contracts.LongHorizon.CaseSettings × FV.Contracts.LongHorizon.Command)) : IO UInt32 := do
  let c := res.case
  let n := res.mesh.widths.size
  let r : FV1D.ReconstructionOption Float := match c.scheme with
    | .firstOrder => .firstOrder
    -- On a symmetric uniform cell, limiting both centred face traces gives the MC slope.
    | .muscl "barth-jespersen" => .muscl .mc
    | .muscl name => .muscl ((limiterOfName? name).getD .none)
    | .weno ε => .wenoJS5 ε
  let integrator : FV1D.TimeIntegrator := match c.time.integrator with
    | "fe" => .forwardEuler
    | "ssprk2" => .ssprk2
    | _ => .ssprk3
  let schedule : Schedule := match c.time.stop, c.time.policy with
    | .steps k, _ => .fixedSteps k
    | .finalTime t, "adaptive" => .adaptive t
    | .finalTime t, _ => .fixedTime t
  let options : NumericalOptions := ⟨c.time.cfl, c.time.cflMax, integrator, schedule⟩
  let dx := 1 / n.toFloat
  let (mesh, grading) : FV1D.MeshOption Float × String := match c.grading with
    | .uniform => (.uniform dx, "uniform")
    | .geometric _ => (.explicit res.mesh.widths, "geometric")
    | .widths _ => (.explicit res.mesh.widths, "widths")
    | .map _ => (.explicit res.mesh.widths, "map")
  let meshKind := if grading == "uniform" then "uniform" else s!"case-{grading}"
  let w := mesh.toWidths n
  let xs := res.mesh.centers
  let consts := c.constants.map (·.value)
  let reference (t : Float) : Except String (Option (Array (List Float))) :=
    match c.exact with
    | none => pure none
    | some e => do
      let state ← CaseFile.sample "$.exact_solution" c.model consts res.mesh e t
      pure (some (state.map (·.toList)))
  let shockMetadata ←
    if f6.any (·.1.shockBenchmark) then
      match FV.Contracts.LongHorizon.shockMetadata c res.mesh with
      | .ok record => pure (some record)
      | .error msg => return ← FV.Contracts.LongHorizon.rejectNative msg
    else pure none
  let components := CaseFile.components c.model
  let stateWords := (List.range components.length).toArray.flatMap fun k =>
    res.initial.map fun q => CaseFile.word q[k]!
  let natOrNull (v : Option Nat) : Json := v.elim Json.null toJson
  let resolved := Json.mkObj ([
    ("cells", toJson n), ("grading", toJson grading), ("seam_ratio", RunOutput.number res.mesh.seamRatio),
    ("initial_sampling", c.initial.sampling.toJson),
    ("exact_sampling", c.exact.elim Json.null (·.sampling.toJson)),
    ("widths_words_sha256", toJson (wordsSha256 (w.map CaseFile.word))),
    ("initial_state_words_sha256", toJson (wordsSha256 stateWords)),
    ("initial_state_word_order", toJson "component-major: every cell of the first component, then the next")])
  let caseJson := Json.mkObj [
    ("schema_version", toJson (1 : Nat)), ("path", toJson path), ("sha256", toJson (CaseFile.Sha256.hash bytes)),
    ("content", content),
    ("overrides", Json.mkObj [("cells", natOrNull cellsOverride), ("snapshot_every", natOrNull snapshotOverride)]),
    ("resolved", resolved)]
  let initialCondition (extra : List (String × Json)) := Json.mkObj ([
    ("fields", c.initial.fields.toJson), ("sampling", c.initial.sampling.toJson),
    ("constants", toJson (c.constants.map fun k => Json.mkObj [("name", toJson k.name), ("value", toJson k.source)]))]
    ++ extra)
  let run {S : Type} (model : FV1DDriver.Model) (physics : Physics S) (initial : Array S)
      (columns : List String) (row : S → List Float) (certificates : Certificates S) (setup : RunSetup)
      (nativeBranches : Array S → Except String Json := fun _ => .ok .null) :=
    let setup := if let some selection := c.invariantDomain then
      { setup with
        invariantDomain := some selection
        certificateUnavailable := some CaseFile.InvariantDomain.certificateReason }
      else setup
    let certificates := if c.invariantDomain.isSome then
      let status := RunOutput.e1Status "unavailable" CaseFile.InvariantDomain.certificateReason
      { finish := fun _ => pure (status, status) }
      else certificates
    let legacyEligible := c.invariantDomain.isNone &&
      (match model with | .burgers => burgersEligible r options mesh | _ => false)
    let setup := match c.scheme with
      | .muscl "barth-jespersen" => { setup with limiterLabel := some "barth-jespersen" }
      | _ => setup
    driveUnified model physics initial columns row reference certificates r mesh w xs { setup with f6, shockMetadata } dump options output args
      ⟨c.model, r, options.integrator, mesh⟩ legacyEligible request nativeBranches
  let dispatch : IO UInt32 ← match c.model with
  | .burgers => do
    let initial := res.initial.map (·[0]!)
    if c.flux == some .hll then
      let status := RunOutput.e1Status "unavailable" burgersHLLCertificateReason
      let certificates : Certificates Float := { finish := fun _ => pure (status, status) }
      let setup : RunSetup :=
        { meshKind, modelParameters := [("initial_condition", initialCondition [])],
          extra := [("case", caseJson)], errors := c.exact.isSome, burgers := true,
          flux := "hll", fluxDisplay := "HLL", certificateUnavailable := some burgersHLLCertificateReason }
      pure (run .burgers (burgersHLLPhysics mesh n) initial ["u"] (fun q => [q]) certificates setup)
    else
      let physics := match c.invariantDomain with
        | some (.burgersCheck lo hi) => burgersInvariantPhysics r dx n lo hi false
        | some (.burgersScale lo hi) => burgersInvariantPhysics r dx n lo hi true
        | _ => burgersPhysics r mesh n
      let eligible := c.invariantDomain.isNone && burgersEligible r options mesh
      let radius := if eligible && (output.bind (·.e1sBudget)).isSome then
        (physics.radius initial).toOption.map Prod.fst |>.getD 0
        else 0
      let certificates ← if c.invariantDomain.isSome then pure {}
        else burgersCertificates eligible output dx radius initial
      let setup : RunSetup :=
        { meshKind, modelParameters := [("initial_condition", initialCondition [])],
          extra := [("case", caseJson)], errors := c.exact.isSome, burgers := true }
      pure (run .burgers physics initial ["u"] (fun q => [q]) certificates setup)
  | .euler γ => do
    let initial : Array State := res.initial.map fun q => FV1D.triple q[0]! q[1]! q[2]!
    let valid := admissibleWith γ
    if let some i := initial.findIdx? (fun q => !valid q) then
      IO.eprintln s!"fv1d: $.initial_condition: cell {i} is not admissible for the solver (gamma = {sci γ})"
      return 1
    let setup : RunSetup :=
      { meshKind, gamma := some γ, nativeTrace, extra := [("case", caseJson)], errors := c.exact.isSome,
        modelParameters := [("gamma", RunOutput.number γ),
          ("initial_condition", initialCondition [("gamma", RunOutput.number γ)])] }
    let physics := if c.invariantDomain.isSome then eulerInvariantPhysics r dx n γ valid
      else eulerPhysics r mesh n γ valid
    let nativeBranches (u : Array State) := do
      let (method, epsilon) : FV.Contracts.Multidimensional.EulerLineMethod × Float ← match r with
        | .firstOrder => pure (.firstOrder, 0)
        | .muscl .vanLeer => pure (.vanLeer, 0)
        | .wenoJS5 epsilon => pure (.weno, epsilon)
        | _ => throw "scope-mismatch"
      return FV.Contracts.Multidimensional.eulerLineBranches method dx epsilon valid u
    pure (run .euler physics initial eulerColumns
      (fun q => [q 0, q 1, q 2]) {} setup nativeBranches)
  | .advection velocity => do
    let setup : RunSetup :=
      { meshKind, flux := "upwind", fluxDisplay := "Upwind", extra := [("case", caseJson)], errors := c.exact.isSome,
        modelParameters := [("velocity", RunOutput.number velocity), ("initial_condition", initialCondition [])] }
    pure (run .advection (advectionPhysics r mesh n velocity) (res.initial.map (·[0]!))
      ["u"] (fun q => [q]) {} setup)
  dispatch

private def md64LineEligible (c : CaseFile.Case) : Bool :=
  let isEuler := match c.model with | .euler _ => true | _ => false
  let uniform := match c.grading with | .uniform => true | _ => false
  let supported := match c.scheme with
    | .firstOrder | .weno _ => true
    | .muscl limiter => limiter == "vanleer"
  let target := match c.time.stop with | .finalTime t => 0 < t | .steps _ => false
  isEuler && uniform && supported && target && c.time.integrator == "ssprk3" && c.invariantDomain.isNone

/-- Load and fully validate a case before any output is written. Invalid input exits with code 1. -/
private def caseMain (rawArgs args : List String) (output : Option RunOutput.Options)
    (request : Option FV.Contracts.Certification.GuaranteeRequest) (nativeTrace : Option FV.Contracts.Multidimensional.NativeCapture.Request)
    (f6Command : Option FV.Contracts.LongHorizon.Command) (f7Verify : Option System.FilePath) :
    IO UInt32 := do
  let bad (msg : String) : IO UInt32 := do
    IO.eprintln s!"fv1d: {msg}\n{usageFV}"
    return 1
  let invalid (msg : String) : IO UInt32 := do
    IO.eprintln s!"fv1d: {msg}"
    return 1
  let (path, cells, dump) ← match parseCaseArgs args none none false with
    | .ok value => pure value
    | .error e => return ← bad e
  let bytes ← try IO.FS.readBinFile path catch e => return ← invalid s!"cannot read {path}: {e}"
  let some text := String.fromUTF8? bytes | return ← invalid s!"{path} is not valid UTF-8"
  let f9 := F9Driver.selected text
  if f9 || F8Driver.selected text then
    let budget := output.any fun o =>
      o.e1Budget.isSome || o.e1sBudget.isSome || o.interval.isSome || o.eulerInterval.isSome
    if cells.isSome || dump || request.isSome || nativeTrace.isSome || f6Command.isSome ||
        f7Verify.isSome || rawArgs.contains "--snapshot-every" || budget then
      return ← if f9 then F9Driver.fail "incompatible-options" else F8Driver.fail "incompatible-options"
    return ← if f9 then F9Driver.generate 1 bytes output else F8Driver.generate 1 bytes output
  match F7Driver.selection text with
  | .error reason => return ← F7Driver.fail reason
  | .ok (some selected) =>
    if f6Command.isSome || nativeTrace.isSome || request.isSome || dump ||
        (f7Verify.isSome && output.isSome) then
      return ← F7Driver.fail "unsupported-speed-policy-route"
    return ← try F7Driver.lineCase admissibleWith selected bytes cells output f7Verify
      catch e => F7Driver.fail (toString e)
  | .ok none =>
    if f7Verify.isSome then return ← F7Driver.fail "unsupported-speed-policy-route"
  let (f6, caseText) ← match f6Command with
    | none => pure (none, text)
    | some command =>
      if cells.isSome || output.isSome || dump || request.isSome || nativeTrace.isSome then
        return ← FV.Contracts.LongHorizon.rejectNative "incompatible-options"
      match (Json.parse text).bind FV.Contracts.LongHorizon.decodeCaseSettings with
      | .error msg => return ← FV.Contracts.LongHorizon.rejectNative msg
      | .ok (settings, legacy) => pure (some (settings, command), legacy.compress)
  let c ← match CaseFile.decode caseText with
    | .ok c => pure c
    | .error e => return ← invalid e
  if nativeTrace.isSome && !md64LineEligible c then return ← invalid "md64: unsupported-route"
  if f6.isSome then
    let uniform := match c.grading with | .uniform => true | _ => false
    let supportedModel := match c.model with | .burgers | .euler _ => true | _ => false
    let supportedScheme := match c.scheme with
      | .firstOrder => c.cells ≥ 2
      | .muscl name => name == "vanleer" && c.cells ≥ 3
      | .weno _ => c.cells ≥ 6
    unless uniform && supportedModel && supportedScheme && c.cells ≤ 64 &&
        c.invariantDomain.isNone && c.flux != some .hll do
      return ← FV.Contracts.LongHorizon.rejectNative "unsupported-route"
  if let .muscl "barth-jespersen" := c.scheme then
    let budget := output.any (fun o => o.e1Budget.isSome || o.e1sBudget.isSome || o.interval.isSome || o.eulerInterval.isSome)
    if c.invariantDomain.isNone && (request.isSome || budget) then
      return ← invalid "$.scheme.limiter: certificate requests for this uniform slope use mc"
  if let (.widths values, some k) := (c.grading, cells) then
    if k != values.size then
      return ← invalid s!"--cells {k} conflicts with $.mesh.grading.values ({values.size} widths)"
  -- Resolve the mesh and sample both conditions (the exact solution at t = 0) before creating any output.
  let res ← match CaseFile.resolve c cells (some 0) with
    | .ok r => pure r
    | .error e => return ← invalid e
  if nativeTrace.isSome then
    if let .weno _ := c.scheme then
      if res.mesh.widths.size < 5 then return ← invalid "md64: unsupported-route"
  let content := (Json.parse text).toOption.getD Json.null
  let snapshotOverride := if rawArgs.contains "--snapshot-every" then output.map (·.every) else none
  let output := output.map fun o => match snapshotOverride, c.snapshotEvery with
    | none, some k => { o with every := k }
    | _, _ => o
  runCase path bytes content res cells snapshotOverride dump output args request nativeTrace f6

def main (args : List String) : IO UInt32 := do
  if args.contains "--f9-refusal-evidence" then
    return ← F9Driver.refusalCommand 1 args
  if args.contains "--f9-verify" then
    return ← F9Driver.command 1 args
  if args.contains "--f8-face-check" || args.contains "--f8-verify" then
    return ← F8Driver.command 1 args
  if let ["--f7-face-check", path] := args then
    return ← CFDLean.Exec.FV.Contracts.EulerFace.runFaceControl 1 ⟨path⟩
  if args.contains "--f7-face-check" then return ← F7Driver.fail "invalid-f7-face-check-option"
  let (args, f7Verify) ← match F7Driver.splitVerify args with
    | .ok result => pure result
    | .error reason => return ← F7Driver.fail reason
  let bad (msg : String) : IO UInt32 := do
    IO.eprintln s!"fv1d: {msg}\n{usageFV}"
    return 1
  let (args, f6) ← match FV.Contracts.LongHorizon.parseCommand args with
    | .ok parsed => pure parsed
    | .error msg => return ← FV.Contracts.LongHorizon.rejectNative msg
  let (args, nativeTrace) ← match FV.Contracts.Multidimensional.NativeCapture.parseOption args with
    | .ok result => pure result
    | .error msg => return ← bad msg
  let (args, requestFile) ← match FV.Contracts.Certification.splitGuarantees args with
    | .ok result => pure result
    | .error msg => return ← bad msg
  let rawArgs := args
  let (args, output) ← match RunOutput.parse args (enableInterval := true) with
    | .ok result => pure result
    | .error e => return ← bad e
  if requestFile.isSome && output.isNone then return ← bad "--guarantees requires --output"
  let request ← match requestFile with
    | none => pure none
    | some file => do
      let bytes ← try FP2RequestStream.read file catch e => return ← bad s!"cannot read {file}: {e}"
      match FV.Contracts.Certification.parseGuarantees bytes with
      | .error msg => return ← bad msg
      | .ok value => pure (some value)
  caseMain rawArgs args output request nativeTrace f6 f7Verify
