import CFDLean.Exec.FV.Contracts.EulerHO.Options
import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalSpeed
import CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBlendTableau
import Driver

/-! Case-selected physical execution through a single stage and scatter implementation. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Lean EulerBoundary
open scoped E1
open Mesh2D (Values)

structure PhysicalRunFailure where
  step : Nat
  stage : StageFailure

private def refuse (reason : String) : PhysicalRunFailure :=
  ⟨0, ⟨{ reason }, 0, none, false⟩⟩

private def reconstructionName : CaseFile.Reconstruction → String
  | .firstOrder => "first-order"
  | .muscl _ => "muscl"
  | .weno _ => "weno-js5"

private def speedEvidence (selected : Option PhysicalSpeedSelection) : Json :=
  match selected with
  | none => .null
  | some selected =>
    let face := selected.choice
    Json.mkObj [
      ("normal", toJson [toString selected.normal.1, toString selected.normal.2]),
      ("face_factor", toJson (toString selected.measure)),
      ("coefficient_word", toJson (CaseFile.word face.coefficient)),
      ("effective_speed", toJson (toString face.effectiveSpeed)),
      ("precisions", toJson face.precisions),
      ("seed_precisions", toJson face.seedPrecisions),
      ("bounds", F7Driver.boundsJson face.evidence),
      ("wave_seed", face.seed.elim .null F7Driver.seedJson),
      ("probes", .arr (face.probes.map F7Driver.probeJson))]

def cflOptions (time : CaseFile.Time) (method : FV1D.TimeIntegrator) : FV1DDriver.NumericalOptions :=
  let schedule := match time.stop with
    | .steps n => FV1DDriver.Schedule.fixedSteps n
    | .finalTime t => if time.policy == "adaptive" then .adaptive t else .fixedTime t
  ⟨time.cfl, time.cflMax, method, schedule⟩

/-- Only valid per-volume rates enter the common planner. A zero-step case
does not evaluate the callback at all. -/
def plannedFromStage (options : FV1DDriver.NumericalOptions)
    (rate : Unit → Except PhysicalRunFailure Float) : Except PhysicalRunFailure FV1DDriver.Plan := do
  if let .fixedSteps 0 := options.schedule then return ⟨some 0, none⟩
  let value ← rate ()
  unless value.isFinite && 0 ≤ value do throw (refuse "invalid-planned-stage-rate")
  (FV1DDriver.planFromRate options 1 value).mapError fun message => refuse
    (if message == "zero initial speed requires --final-time" then "zero-initial-speed-requires-final-time"
     else if message == "CFL times minimum width must be finite and positive" then "invalid-planned-cfl-scale"
     else message)

private def preparedRate {n : Nat} (rates : Values Float n) : Float :=
  if rates.toArray.all (fun r => r.isFinite && 0 ≤ r) then (CFDLean.Exec.FV.maximumCellRate rates).1
  else (0 : Float) / 0

structure StageRun where
  body : Json
  expandedStep : Option Json
  expandedBatch : Option (Array Json)

def expandedBatchLimit : Nat := 384 * 1024 * 1024

def collectExpandedStep (used : Nat) (steps : Option (Array Json)) (step : Json) :
    Nat × Option (Array Json) :=
  match steps with
  | none => (used, none)
  | some rows =>
    let bytes := step.compress.utf8ByteSize
    if withinStageLimit EulerBoundary.reportCap bytes &&
        withinStageLimit expandedBatchLimit (used + bytes) then
      (used + bytes, some (rows.push step))
    else (used, none)

/-- A successful collector entry contains the unchanged full step
before the compact projection. A refused entry provides no batch. -/
theorem collectExpandedStep_sound (used next : Nat) (steps rows : Array Json) (step : Json)
    (accepted : collectExpandedStep used (some steps) step = (next, some rows)) :
    rows = steps.push step := by
  unfold collectExpandedStep at accepted
  dsimp only at accepted
  split at accepted <;> simp_all

/-- Project the already checked native visits and keep their original byte identities. -/
def compactVisits (input output : Json) (visits : Array Json) : Except String (Array Json) := do
  let mut previous := input
  let mut projected := #[]
  for row in visits do
    let kind ← (← row.getObjVal? "kind").getStr?
    let next ← row.getObjVal? "output_words"
    let base := [("label", ← row.getObjVal? "label"), ("kind", toJson kind), ("output_words", next),
      ("regenerated_stage_sha256", toJson (CaseFile.Sha256.hash row.compress.toUTF8))]
    let fields ← match kind with
      | "forward" => do
        unless (← row.getObjVal? "input_words") == previous do throw "f9-compact-state-link"
        let kept ← ["time_word", "cell_rate_words", "mean_entropy_ledger"].mapM fun key => do
          return (key, ← row.getObjVal? key)
        let faces ← ["interior", "boundary"].mapM fun key => do
          let values ← (← row.getObjVal? key).getArr?
          return (key, .arr (← values.mapM (·.getObjVal? "transfer_words")))
        pure (kept ++ faces)
      | "blend" =>
        pure ((row.getObjVal? "epo_stage_checks").toOption.toList.map ("epo_stage_checks", ·))
      | _ => throw "f9-compact-visit-kind"
    projected := projected.push (Json.mkObj (base ++ fields))
    previous := next
  unless previous == output do throw "f9-compact-state-link"
  return projected

def runScheduled {q : Nat} (requested : PhysicalOptions)
    (sites : PhysicalSites requested.config.mesh q)
    (lift : Cells Float requested.config.mesh.cells → Except String (PhysicalSamples NativeState q))
    (integrate : FaceIntegration q) (lobatto : Bool)
    (reference : Float → Except String (Option Json) := fun _ => .ok none)
    (epoRange : Option (EpoRange requested.config.mesh.cells) := none)
    (musclClosure : Array Json := #[]) (recordMeanRefusal : Bool := false) :
    Except PhysicalRunFailure StageRun := do
  let c := requested.config
  let tableau := stageTableau (α := Float) requested.method
  let weights := tableauTransferWeights (stageTableau requested.method)
  let select := physicalSpeed requested.scheme.speed c.gammaExact
  let epo := requested.scheme.correction == .epo
  let blend := requested.scheme.correction == .blend
  let reconstructionBlend := requested.scheme.correction == .blendReconstruction
  let speed := requested.scheme.speed.elim "legacy-endpoints" (·.name)
  let quadrature := sampleWeights c.dimension q lobatto
  if epo && epoRange.isNone then throw (refuse "missing-epo-stencil")
  let prepare (step : Option Float) (ledger : EpoLedger c.mesh.cells) :=
    if blend then prepareBlendStage c sites lift select integrate quadrature lobatto step recordMeanRefusal
    else if reconstructionBlend then
      prepareReconstructionBlendStage c sites lift select integrate quadrature lobatto step
        (fun evidence => (speed, speedEvidence evidence)) recordMeanRefusal
    else match epoRange.filter (fun _ => epo) with
      | some range => prepareEpoStage c sites lift select integrate quadrature range ledger
      | none => fun model label time u => do
        let (inside, outside, samples) ← preparePhysicalFaces c sites lift select integrate model label time u
        return (inside, outside, ⟨samples, samples, #[], none⟩)
  let inspect (ledger : EpoLedger c.mesh.cells) (time : Float) (u : Cells Float c.mesh.cells) :=
    prepareNativeForward c (prepare none ledger) IntegratedFace.access IntegratedFace.access 0 time u
  let forwardLedger dt ledger stage :=
    if epo then advanceEpoLedger c quadrature sites lobatto requested.scheme.speed dt ledger stage recordMeanRefusal
    else .ok ledger
  let blendLedger label a left b right output :=
    if epo then blendEpoLedger c requested.method label a left b right output
    else if reconstructionBlend then do
      let record ← reconstructionCombination c requested.method label left.1 right.1 output
      return { right.2 with visits := right.2.visits.push (label, record) }
    else .ok right.2
  unless requested.initial.toArray.all (fun u =>
      admissibleFloat c.gamma u && (exactState u).toOption.any (admissibleQ c.gammaExact)) do
    throw (refuse "inadmissible-initial-state")
  let (options, cflMax, fixed) := match requested.schedule with
    | .steps dt count cflMax => (none, cflMax, some (FV1DDriver.Plan.mk (some count) (some dt)))
    | .cfl time => (some (cflOptions time requested.method), time.cflMax, none)
  let first ← match options with
    | none => pure none
    | some options =>
      match options.schedule with
      | .fixedSteps 0 => pure none
      | _ => some <$> (inspect {} 0 requested.initial).mapError (fun stage => ⟨0, stage⟩)
  let plan ← match fixed, options with
    | some fixed, _ => pure fixed
    | none, some options => plannedFromStage options fun _ =>
      match first with
      | some cached => .ok (preparedRate cached.rates)
      | none => .error (refuse "missing-initial-stage-rate")
    | _, _ => throw (refuse "missing-schedule")
  let mut u := requested.initial
  let mut ledger : EpoLedger c.mesh.cells := {}
  let mut time : Float := 0
  let mut log := #[]
  let mut totalBytes := 0
  let mut expandedStep := none
  let mut expandedBytes := 0
  let mut expandedBatch := if requested.expandAll then some #[] else none
  let count := plan.count.getD 256
  unless count ≤ 256 do throw (refuse "physical-step-scope")
  let adaptiveTarget := options.bind fun options =>
    match options.schedule with | .adaptive t => some t | _ => none
  let planningRecord (id step : Nat) (kind : String) (prepared : NativePrepared c.mesh
      (IntegratedFace c.mesh.cells q (InteriorNode (Option PhysicalSpeedSelection)))
      (IntegratedFace c.mesh.cells q (BoundaryNode (Option PhysicalSpeedSelection)))
      (RadialSelection (q := q))) :=
    let unavailable := (prepared.context.blendEvidence.bind fun row =>
      (row.getObjVal? "high_failure").toOption).getD .null
    Json.mkObj [("id", toJson id), ("kind", toJson kind), ("step", toJson step),
      ("label", toJson prepared.label), ("time_word", toJson (CaseFile.word prepared.time)),
      ("input_sha256", toJson (CaseFile.Sha256.hash (statesJson prepared.input).compress.toUTF8)),
      ("rate_words", toJson (prepared.rates.toArray.map CaseFile.word)), ("high_failure", unavailable)]
  let mut plans := #[]
  if reconstructionBlend && adaptiveTarget.isNone then
    if let some prepared := first then plans := plans.push (planningRecord 0 0 "fixed-initial" prepared)
  for i in [:count] do
    if adaptiveTarget.any (· ≤ time) then break
    let mut cache := if i == 0 then first else none
    let dt ← match plan.dt with
      | some dt => pure dt
      | none =>
        let some options := options | throw (refuse "missing-adaptive-schedule")
        let current ← match cache with
          | some prepared => pure prepared
          | none => (inspect ledger time u).mapError (fun stage => ⟨i, stage⟩)
        let rate := preparedRate current.rates
        unless rate.isFinite && 0 ≤ rate do throw ⟨i, ⟨{ reason := "invalid-planned-stage-rate" }, 0, none, false⟩⟩
        cache := some current
        pure (F7Driver.adaptiveDt options plan time rate)
    let mut planRef := if !reconstructionBlend || plans.isEmpty then none else some 0
    if reconstructionBlend && adaptiveTarget.isSome then
      let some prepared := cache | throw (refuse "missing-adaptive-reconstruction-plan")
      planRef := some plans.size
      plans := plans.push (planningRecord plans.size i "adaptive-step" prepared)
    let nextTime := time + dt
    unless dt.isFinite && dt > 0 && nextTime.isFinite && nextTime > time do
      throw ⟨i, ⟨{ reason := "physical-time-stagnation" }, 0, none, false⟩⟩
    let dtExact ← (exactWord dt).mapError fun problem => ⟨i, ⟨problem, 0, none, false⟩⟩
    let ((out, nextLedger), visits) ← (nativeStepWithPayload c (prepare (some dt)) IntegratedFace.access IntegratedFace.access
      forwardLedger blendLedger time dt cflMax tableau u ledger (if blend || reconstructionBlend then none else cache)).mapError (fun stage => ⟨i, stage⟩)
    let receipt (label : Nat) : Json :=
      ((nextLedger.visits.find? (fun row => row.1 == label)).map (·.2)).getD .null
    let mut stageRows := #[]
    let mut transfers := #[]
    for visit in visits do
      match visit with
      | .forward stage =>
        let fail problem : PhysicalRunFailure := ⟨i, ⟨problem, stage.label, none, false⟩⟩
        let samples := stage.prepared
        let applied := { stage with prepared := samples.applied }
        let observation ← (physicalSampleAudit c.gamma c.dimension lobatto stage.input samples.applied).mapError fail
        let meanEntropy ← (nativeMeanEntropyLedger c dtExact stage.input stage.output
          (stage.inside.map (·.transfer)) (stage.outside.map (·.transfer))).mapError fail
        let recorded := ((nativeQuadratureStageJson c speedEvidence applied).setObjVal!
          "sample_observations" observation).setObjVal! "mean_entropy_ledger" meanEntropy
        let row := if epo then
          let raw := match physicalSampleAudit c.gamma c.dimension lobatto stage.input samples.raw with
            | .ok row => row
            | .error problem => Json.mkObj [("refusal", toJson problem.reason)]
          let recorded := recorded.setObjVal! "raw_column_samples" (nodeGroupWords samples.raw.columns)
          let recorded := recorded.setObjVal! "raw_row_samples" (nodeGroupWords samples.raw.rows)
          ((recorded.setObjVal! "raw_sample_observations" raw).setObjVal!
            "epo_factors" (.arr samples.corrections)).setObjVal! "epo_stage_checks" (receipt stage.label)
          else recorded
        let row ← match samples.blendEvidence with
          | none => pure row
          | some proof => do
            unless (proof.getObjVal? "candidate_words").toOption == some (statesJson stage.output) do
              throw (fail { reason := "blend-update-disagrees-with-scatter" })
            if reconstructionBlend then
              let visit ← (proof.getObjVal? "visit").mapError fun reason => fail { reason }
              let recorded := (row.setObjVal! "raw_column_samples" (nodeGroupWords samples.raw.columns))
                |>.setObjVal! "raw_row_samples" (nodeGroupWords samples.raw.rows)
              pure (recorded.setObjVal! "reconstruction_blend" (visit.setObjVal! "plan_ref" (toJson planRef)))
            else
              pure (row.setObjVal! "face_blend_checks" proof)
        stageRows := stageRows.push row
        let some weight := weights[stage.label]? | throw (fail { reason := "missing-tableau-weight" })
        transfers := transfers.push (weight, stage.outside.map (·.transfer))
      | .blend label output =>
        let row := Json.mkObj [
          ("label", toJson label), ("kind", toJson "blend"), ("output_words", statesJson output)]
        let row := if epo then row.setObjVal! "epo_stage_checks" (receipt label)
          else if reconstructionBlend then row.setObjVal! "combination_entropy_check" (receipt label) else row
        stageRows := stageRows.push row
    let budget ← (nativeComponentLedger c u out dtExact transfers).mapError fun problem =>
      ⟨i, ⟨problem, 0, none, false⟩⟩
    let record := Json.mkObj [
      ("step", toJson i), ("time_word", toJson (CaseFile.word time)), ("dt_word", toJson (CaseFile.word dt)),
      ("next_time_word", toJson (CaseFile.word nextTime)), ("components", budget), ("stages", .arr stageRows)]
    let record ← if reconstructionBlend then do
      let total ← (reconstructionStepTotal c requested.method dtExact stageRows budget).mapError fun reason =>
        ⟨i, ⟨{ reason }, 0, none, false⟩⟩
      pure (record.setObjVal! "reconstruction_blend_total" total)
    else pure record
    if requested.expansion == some i then
      expandedStep := some record
    if requested.expandAll then
      let (bytes, batch) := collectExpandedStep expandedBytes expandedBatch record
      expandedBytes := bytes
      expandedBatch := batch
    let record ← if requested.profile == .compact then do
      let stages ← (compactVisits (statesJson u) (statesJson out) stageRows).mapError fun reason =>
        ⟨i, ⟨{ reason }, 0, none, false⟩⟩
      pure (record.setObjVal! "stages" (.arr stages))
    else pure record
    totalBytes := totalBytes + record.compress.utf8ByteSize
    unless withinStageLimit requested.profile.diskLimit totalBytes do
      throw ⟨i, ⟨{ reason := "report-limit" }, 0, none, false⟩⟩
    log := log.push record
    u := out
    ledger := { nextLedger with visits := #[] }
    time := nextTime
  if adaptiveTarget.any (time < ·) then
    throw ⟨log.size, ⟨{ reason := "physical-step-scope" }, 0, none, false⟩⟩
  let limiter := match requested.scheme.reconstruction with
    | .muscl name => some name
    | _ => none
  let schedule := match requested.schedule with
    | .steps step count maximum =>
      Json.mkObj [("kind", toJson "prescribed"), ("dt_word", toJson (CaseFile.word step)),
        ("count", toJson count), ("cfl_max_word", toJson (CaseFile.word maximum))]
    | .cfl time =>
      Json.mkObj [("kind", toJson time.policy), ("cfl_word", toJson (CaseFile.word time.cfl)),
        ("cfl_max_word", toJson (CaseFile.word time.cflMax)), ("planned_count", toJson plan.count),
        ("planned_dt_word", toJson (plan.dt.map CaseFile.word))]
  let exact ← (reference time).mapError refuse
  let body := Json.mkObj [
    ("dimension", toJson c.dimension), ("mesh_sha256", toJson (CaseFile.Sha256.hash (meshConfigJson c).compress.toUTF8)),
    ("reconstruction", toJson (reconstructionName requested.scheme.reconstruction)),
    ("limiter", toJson limiter), ("speed", toJson speed),
    ("integrator", toJson (FV1DDriver.integratorName requested.method)), ("schedule", schedule),
    ("correction", toJson requested.scheme.correction.name),
    ("t_final_word", toJson (CaseFile.word time)), ("mesh", meshConfigJson c),
    ("reference_volumes", toJson (c.mesh.exact.volume.toArray.map toString)),
    ("reference_line_faces", toJson (c.mesh.exactLineFaces.map toString)),
    ("initial_words", statesJson requested.initial), ("final_words", statesJson u),
    ("sampled_reference", exact.getD .null), ("steps", .arr log)]
  let body := if musclClosure.isEmpty then body else body.setObjVal! "muscl_closure" (.arr musclClosure)
  let body := if reconstructionBlend then body.setObjVal! "reconstruction_blend_plans" (.arr plans) else body
  return ⟨body, expandedStep, expandedBatch⟩

def runPhysical (requested : PhysicalOptions) (integrateGauss : FaceIntegration 3)
    (recordMeanRefusal : Bool := false) :
    Except PhysicalRunFailure StageRun := do
  let c := requested.config
  match requested.scheme.reconstruction with
  | .firstOrder =>
    let sites ← (if c.dimension == 1 then PhysicalSites.line c.mesh
      else PhysicalSites.indexedMidpoint c.mesh).mapError refuse
    runScheduled requested sites (pure ∘ liftFirstSamples c.dimension) integratePoint false (recordMeanRefusal := recordMeanRefusal)
  | .muscl "barth-jespersen" =>
    if c.dimension == 1 then
      let widths := c.mesh.exact.volume.toArray
      let some line := BoundedReconstruction.MUSCLLine.prepare widths
        | throw (refuse "invalid-geometric-line")
      let sites ← (PhysicalSites.line c.mesh).mapError refuse
      runScheduled requested sites (liftGeometricLineSamples line) integratePoint false
        (epoRange := some (boundedLineRange c.gammaExact (.muscl line))) (musclClosure := musclClosureJson (.muscl line))
        (recordMeanRefusal := recordMeanRefusal)
    else
      let some vertices := c.mesh.exactVertices | throw (refuse "missing-physical-vertices")
      let some chart := requested.chart.orElse (fun _ =>
        (c.mesh.tensorGeometry.map (·.chart.val)).orElse (fun _ => (inferAffineChart vertices.toArray).map (·.val)))
        | throw (refuse "inapplicable-affine-chart")
      let lift ← (BoundedReconstruction.TensorLift.prepare chart false).mapError refuse
      let sites ← (PhysicalSites.tensor c.mesh chart midpointRule).mapError refuse
      runScheduled requested sites (liftGeometricTensorSamples lift) integratePoint false
        (epoRange := some (boundedTensorRange c.gammaExact lift))
        (musclClosure := musclClosureJson lift.columns.normal (some lift.rows.normal))
        (recordMeanRefusal := recordMeanRefusal)
  | reconstruction =>
    let (weno, limiter, epsilon) ← match reconstruction with
      | .muscl name =>
        let some limiter := limiterOfName? name | throw (refuse "unavailable-f9-geometric-limiter")
        pure (false, limiterSlope limiter, 0)
      | .weno epsilon => pure (true, (fun a _ => a), epsilon)
      | .firstOrder => throw (refuse "invalid-f9-reconstruction")
    if c.dimension == 1 then
      let line ← (BoundedReconstruction.NormalLine.prepare weno c.mesh.exact.volume.toArray).mapError refuse
      let sites ← (PhysicalSites.line c.mesh).mapError refuse
      runScheduled requested sites (liftLineSamples line limiter epsilon) integratePoint weno
        (epoRange := some (boundedLineRange c.gammaExact line)) (musclClosure := musclClosureJson line)
        (recordMeanRefusal := recordMeanRefusal)
    else
      let some vertices := c.mesh.exactVertices | throw (refuse "missing-physical-vertices")
      let some chart := requested.chart.orElse (fun _ =>
        (c.mesh.tensorGeometry.map (·.chart.val)).orElse (fun _ => (inferAffineChart vertices.toArray).map (·.val)))
        | throw (refuse "inapplicable-affine-chart")
      let lift ← (BoundedReconstruction.TensorLift.prepare chart weno).mapError refuse
      if weno then
        let sites ← (PhysicalSites.tensor c.mesh chart gaussRule).mapError refuse
        runScheduled requested sites (liftTensorSamples lift gaussRule limiter epsilon)
          integrateGauss true (epoRange := some (boundedTensorRange c.gammaExact lift))
          (recordMeanRefusal := recordMeanRefusal)
      else
        let sites ← (PhysicalSites.tensor c.mesh chart midpointRule).mapError refuse
        runScheduled requested sites (liftTensorSamples lift midpointRule limiter epsilon)
          integratePoint false (epoRange := some (boundedTensorRange c.gammaExact lift))
          (musclClosure := musclClosureJson lift.columns.normal (some lift.rows.normal))
          (recordMeanRefusal := recordMeanRefusal)

end CFDLean.Exec.FV.Contracts.EulerHO
