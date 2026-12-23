import CFDLean.Exec.FV.Contracts.EulerHO.BlendExecution
import CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBlendTrial

/-! Reconstruction-budget correction uses the checked physical stage, with a
piecewise-constant seed on the same quadrature and one shared factor per face. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Lean EulerBoundary
open Mesh2D (Values Area)

private abbrev Speed := Option PhysicalSpeedSelection
private abbrev Inside (c : PhysicalConfig) (q : Nat) :=
  Values (IntegratedFace c.mesh.cells q (InteriorNode Speed)) c.mesh.inside
private abbrev Outside (c : PhysicalConfig) (q : Nat) :=
  Values (IntegratedFace c.mesh.cells q (BoundaryNode Speed)) c.mesh.outside

private def locatedJson (c : PhysicalConfig) (failure : LocatedStageFailure) : Json :=
  let stage := failure.stage
  let patch := if stage.external then stage.face.bind fun f =>
    if h : f < c.mesh.outside then some (c.patch ⟨f, h⟩).name else none
    else none
  Json.mkObj [("class", toJson "high-unavailable"), ("reason", toJson stage.problem.reason),
    ("label", toJson stage.label), ("face", toJson stage.face), ("node", toJson failure.node),
    ("patch", toJson patch)]

private def locatedStage (pass : RefusalPass) (located : LocatedStageFailure) : StageFailure :=
  { located.stage with problem := { located.stage.problem.inPass pass with node := located.node } }

private def onlyHighUnavailable (problem : FaceFailure) : Bool :=
  ["sonic-open", "stagnant-open", "nonpositive-wall-pressure", "positive-entropy-defect"]
    |>.contains problem.reason

private def endpointTransfer {c : PhysicalConfig} {q : Nat}
    (inside : Inside c q) (outside : Outside c q) : BlendTransfers c Float :=
  ⟨inside.map (·.transfer), outside.map (·.transfer)⟩

private def combinedFace {n q : Nat} {Record : Type}
    (factor : ℚ) (low high : IntegratedFace n q Record) : IntegratedFace n q Record :=
  let record := if factor == 0 then low else high
  { record with transfer := mixedTransfer factor low.transfer high.transfer, rate := max low.rate high.rate }

private def inputBudget {c : PhysicalConfig} {q : Nat}
    (columns : PhysicalSamples NativeState q) (weights : Array ℚ) (base : Cells ℚ c.mesh.cells)
    (i : Fin c.mesh.cells) : Except FaceFailure (ReconstructionBudgetInput weights.size) := do
  let some x := columns.columns[i.val]? | throw { reason := "missing-sample-column" }
  let y := columns.rows[i.val]?.map (·.toArray) |>.getD #[]
  let input ← ReconstructionBudgetInput.ofGroups base[i] weights (x.toArray ++ y)
  input.validate c.gammaExact
  return input

private def prepareTrial {q n : Nat} (c : PhysicalConfig) (base : LocalBlendBase c)
    (input : Values (ReconstructionBudgetInput n) c.mesh.cells)
    (lowIn highIn : Inside c q) (lowOut highOut : Outside c q) (record : Bool) :
    Except FaceFailure (ReconstructionTrialData c q n) := do
  let interior ← Vector.ofFnM fun f : Fin c.mesh.inside => do
    let low := lowIn[f]
    let high := highIn[f]
    let geometry := c.mesh.exact.interior[f]
    return ⟨← reconstructionInteriorData low record, ← reconstructionInteriorData high record,
      CartesianEuler.pack (← exactState low.transfer), CartesianEuler.pack (← exactState high.transfer),
      base.decoded[geometry.owner], geometry.area, none⟩
  let exterior ← Vector.ofFnM fun f : Fin c.mesh.outside => do
    let low := lowOut[f]
    let high := highOut[f]
    let (owner, area) := c.mesh.exact.boundary[f]
    let lowData ← reconstructionExteriorData c.gamma low record
    let highData ← reconstructionExteriorData c.gamma high record
    let mismatch := (List.finRange q).find? fun j =>
      low.nodes[j].realized.resolved.name != high.nodes[j].realized.resolved.name ||
        lowData[j].isDirect != highData[j].isDirect
    return ⟨lowData, highData, CartesianEuler.pack (← exactState low.transfer),
      CartesianEuler.pack (← exactState high.transfer), base.decoded[owner], area, mismatch.map (·.val)⟩
  return ⟨base, endpointTransfer highIn highOut, interior, exterior, input⟩

private def faceRef {c : PhysicalConfig} : BlendFace c → String × Nat
  | .inl id => ("interior", id.val)
  | .inr id => ("boundary", id.val)

private def trialJson {c : PhysicalConfig} (face : Option (BlendFace c))
    (factor : ℚ) (failure : Option FaceFailure) (comparison : Json) : Json :=
  let reason := failure.map fun problem =>
    if problem.reason == "illegal-fractional-regime" then problem.reason
    else if problem.reason.startsWith "interval-inconclusive" then "interval-inconclusive" else "violated"
  let ref := face.elim .null fun f =>
    let (location, index) := faceRef f
    Json.mkObj [("location", toJson location), ("index", toJson index)]
  Json.mkObj [("scope", toJson (if face.isSome then "face" else "all-high")), ("face", ref),
    ("factor", toJson (rationalString factor)), ("status", toJson (reason.getD "passed")),
    ("reason", toJson (failure.map (·.reason))), ("comparison", comparison)]

private def stateWords (state : NativeState) : Json := toJson (nativeWords state)

private def wordPair (point : Area Float) : Json := toJson (#[CaseFile.word point.1, CaseFile.word point.2])

private def sideRef {n : Nat} (side : Side n) : Json :=
  match side.polygonEdge with
  | some edge => Json.mkObj [("cell", toJson side.cell.val), ("edge", toJson edge)]
  | none => Json.mkObj [("cell", toJson side.cell.val),
    ("axis", toJson (if side.axis == .alongColumns then "columns" else "rows")), ("upper", toJson side.upper)]

private def lawName : Policy → String
  | .slipWall _ => "slip-wall"
  | .symmetry => "symmetry"
  | .openBoundary => "open"
  | .farField => "far-field"
  | .copyOwner => "copy-owner"

private def endpointJson {q : Nat} {c : PhysicalConfig} {Node : Type}
    (selectionJson : Speed → String × Json) (face : BlendFace c) (endpoint : String)
    (geometry : FaceNodes c.mesh.cells q) (rate : Float) (transfer : NativeState)
    (node : Fin q → Node) (details : Node → Float × Bool × Speed × String × String × Json)
    (neighbor : Option (Side c.mesh.cells)) : Json × Array Json := Id.run do
  let (location, faceId) := faceRef face
  let mut certificates := #[]
  let mut rows := #[]
  for j in List.finRange q do
    let (coefficient, direct, selection, law, regime, fields) := details (node j)
    let id := [("endpoint", toJson endpoint), ("location", toJson location),
      ("face", toJson faceId), ("node", toJson j.val)]
    if selection.isSome then
      let (policy, evidence) := selectionJson selection
      let digest := CaseFile.Sha256.hash evidence.compress.toUTF8
      certificates := certificates.push (Json.mkObj (id ++ [("policy", toJson policy),
        ("rate_word", toJson (CaseFile.word coefficient)), ("selection_sha256", toJson digest)]))
    let source := if direct then "direct" else if selection.isSome then "selected" else "legacy"
    let speed := Json.mkObj [("source", toJson source), ("rate_word", toJson (CaseFile.word coefficient)),
      ("selection_ref", if selection.isSome then Json.mkObj id else .null)]
    let trace := Json.mkObj [("source", toJson (if endpoint == "high" then "raw" else "stage-input")),
      ("owner", sideRef geometry.owner),
      ("neighbor", if direct then .null else neighbor.elim .null sideRef), ("node", toJson j.val)]
    rows := rows.push (Json.mkObj [("site_word_pairs", wordPair geometry.locations[j]),
      ("rate_word", toJson (CaseFile.word coefficient)), ("law", toJson law), ("regime", toJson regime),
      ("fields", fields), ("trace_ref", trace), ("speed_ref", speed)])
  return (Json.mkObj [("status", toJson "available"), ("transfer_words", stateWords transfer),
    ("rate_word", toJson (CaseFile.word rate)), ("node_records", .arr rows), ("failure", .null)], certificates)

private def unavailableEndpoint (reason : Json) : Json :=
  Json.mkObj [("status", toJson "unavailable"), ("transfer_words", .null), ("rate_word", .null),
    ("node_records", .null), ("failure", reason)]

private def interiorEndpoint {c : PhysicalConfig} {q : Nat} (selectionJson : Speed → String × Json)
    (site : Side c.mesh.cells) (f : Fin c.mesh.inside) (endpoint : String)
    (data : IntegratedFace c.mesh.cells q (InteriorNode Speed)) : Json × Array Json :=
  endpointJson selectionJson (.inl f : BlendFace c) endpoint data.geometry data.rate data.transfer
    data.nodes.get (fun node =>
      (node.realized.rate, false, node.selection, "interior", "interior", toJson (#[] : Array Json)))
    (some site)

private def boundaryEndpoint {c : PhysicalConfig} {q : Nat} (selectionJson : Speed → String × Json)
    (f : Fin c.mesh.outside) (endpoint : String)
    (data : IntegratedFace c.mesh.cells q (BoundaryNode Speed)) : Json × Array Json :=
  endpointJson selectionJson (.inr f : BlendFace c) endpoint data.geometry data.rate data.transfer
    data.nodes.get (fun node =>
      let realized := node.realized
      let direct := match boundaryTransfer c.gamma data.geometry.area node.owner realized.coefficient realized.resolved with
        | .prescribed _ => true
        | .exterior _ => false
      let fields := realized.resolved.samples.map fun (field, value) =>
        Json.mkObj [("field", toJson field.name), ("word", toJson (CaseFile.word value))]
      (realized.coefficient, direct, node.selection.join, lawName realized.policy, realized.resolved.name,
        .arr fields)) none

private def intervalJson {p : Nat} (value : E1.Interval.Eval p) : Json :=
  blendIntervalJson (some p) value.result.toOption

private def exactStateJson (value : CartesianEuler.State ℚ) : Json :=
  toJson (value.toArray.map rationalString)

private def faceRow {c : PhysicalConfig} {q : Nat} (face : BlendFace c) (neighbor patch : Json)
    (geometry : FaceNodes c.mesh.cells q) (factor : ℚ) (low high : Json)
    (used : NativeState) (rate : Float) (entropy : Json)
    (advective charge difference : Json := .null) : Json :=
  Json.mkObj [("face", toJson (faceRef face).2), ("owner", sideRef geometry.owner), ("neighbor", neighbor),
    ("patch", patch), ("area_words", wordPair geometry.area),
    ("face_weight_words", toJson (geometry.weights.toArray.map CaseFile.word)),
    ("factor", toJson (rationalString factor)),
    ("disposition", toJson (if factor == 0 then "low" else if factor == 1 then "high" else "mixed")),
    ("low", low), ("high", high), ("applied_transfer_words", stateWords used),
    ("accepted_rate_word", toJson (CaseFile.word rate)), ("paired_entropy", entropy),
    ("physical_advective_reference", advective), ("direct_charge", charge), ("arithmetic_difference", difference)]

private def constantBox (p : Nat) (value : ℚ) : E1.Interval.Eval p :=
  ⟨E1.Interval.round p value value⟩

def lowSeedCellJson (cell : Nat) (seed : ReconstructionCellCheck) (weak : WeakMeanEvidence) : Json :=
  Json.mkObj [("cell", toJson cell), ("density", toJson (rationalString seed.density)),
    ("pressure", toJson (rationalString seed.pressure)),
    ("weak_mean_residual", weakMeanResidualJson weak),
    ("zero_credit_residual", blendIntervalJson seed.precision seed.unbudgeted seed.identity),
    ("output_words", stateWords seed.output)]

theorem weakMeanResidualJson_binding (cell : Nat) (seed : ReconstructionCellCheck)
    (row : WeakMeanEvidence) :
    (lowSeedCellJson cell seed row).getObjVal? "weak_mean_residual" =
      .ok (blendIntervalJson (some row.precision) (some row.box)
        (if row.exactIdentity then some "same-entropy-record" else none)) := rfl

private def nativeReceipt {c : PhysicalConfig} {q n : Nat} (data : ReconstructionTrialData c q n)
    (sites : PhysicalSites c.mesh q) (selectionJson : Speed → String × Json) (time step : Float)
    (weights : Array ℚ) (choice : FaceFactors c.mesh.inside c.mesh.outside)
    (lowIn highIn : Inside c q) (lowOut highOut : Outside c q)
    (checked : Array (Fin c.mesh.cells × ReconstructionCellCheck))
    (weakChecked : Values WeakMeanEvidence c.mesh.cells)
    (lowChecked : Values ReconstructionCellCheck c.mesh.cells) (probes : Array Json) (selection : String) (failure : Json) : Except FaceFailure Json := do
  let hasHigh := failure == .null
  let active := selection == "all-high" || selection == "face-limited"
  let p := 160
  let mut lowEvidence := #[]
  let mut highEvidence := #[]
  let mut inside := #[]
  for f in List.finRange c.mesh.inside do
    let (geometry, far) := sites.interior[f]
    let (low, lowCertificates) := interiorEndpoint selectionJson far f "low" lowIn[f]
    let (high, highCertificates) := if hasHigh then interiorEndpoint selectionJson far f "high" highIn[f]
      else (unavailableEndpoint failure, #[])
    lowEvidence := lowEvidence ++ lowCertificates
    highEvidence := highEvidence ++ highCertificates
    let factor := choice.get (.inl f)
    let used := combinedFace factor lowIn[f] highIn[f]
    let exact := CartesianEuler.pack (← exactState used.transfer)
    let flux := data.interior[f].entropy c.gammaExact p factor exact
    inside := inside.push (faceRow (.inl f) (sideRef far) .null geometry factor low high used.transfer
      used.rate (intervalJson flux))
  let mut outside := #[]
  let zero := (0 : E1.Interval.Eval p)
  let mut patches := c.patches.map fun _ => (Vector.replicate 4 (0 : ℚ), zero, zero, zero)
  for f in List.finRange c.mesh.outside do
    let geometry := sites.boundary[f]
    let patchId := c.patchIndex[f]
    let patch := c.patches[patchId]
    let (low, lowCertificates) := boundaryEndpoint selectionJson f "low" lowOut[f]
    let (high, highCertificates) := if hasHigh then boundaryEndpoint selectionJson f "high" highOut[f]
      else (unavailableEndpoint failure, #[])
    lowEvidence := lowEvidence ++ lowCertificates
    highEvidence := highEvidence ++ highCertificates
    let factor := choice.get (.inr f)
    let used := combinedFace factor lowOut[f] highOut[f]
    let exact := CartesianEuler.pack (← exactState used.transfer)
    let record := data.exterior[f]
    let paired := record.entropy c.gammaExact p factor exact
    let direct := (if factor == 0 then record.low else record.high).toArray.all ReconstructionEntropyNode.isDirect
    let wall := match patch.policy with | .slipWall _ | .symmetry => true | _ => false
    let advective := if wall then zero else
      constantBox p (Mesh2D.Euler.normalMomentum record.anchor.get record.area / record.anchor[0]) *
        stateEntropy p (epoLogTerms p) c.gammaExact record.anchor
    let ideal := fun exact => reconstructionDirectCharge p (epoLogTerms p) c.gammaExact
      record.area record.anchor exact
    let difference := paired - interpolateEntropyFlux factor (ideal record.lowTransfer) (ideal record.highTransfer)
    let charge := if direct then paired else zero
    let identity := if direct && zeroDirect c.gammaExact record.area record.anchor exact then
      some "zero-direct-charge" else none
    let pairedJson := blendIntervalJson (some p) paired.result.toOption identity
    let some (sum, numerical, directSum, physical) := patches[patchId.val]?
      | throw { reason := "missing-blend-reconstruction-patch" }
    patches := patches.set! patchId.val (sum + exact, numerical + paired, directSum + charge, physical + advective)
    outside := outside.push (faceRow (.inr f) .null (toJson patch.name) geometry factor low high used.transfer
      used.rate pairedJson (intervalJson advective)
      (if direct then pairedJson else .null) (if direct then intervalJson difference else .null))
  let cells := checked.map fun (i, row) =>
    let input := data.input[i]
    let precision := row.precision.getD p
    let observe := input.evaluate c.gammaExact precision
    let identity := if observe.constantReconstruction then some "constant-reconstruction" else none
    Json.mkObj [("cell", toJson i.val), ("decoded_mean_residual", exactStateJson input.moment),
      ("raw_entropy_gap", blendIntervalJson (some precision) observe.entropyGap.result.toOption identity),
      ("mean_correction", blendIntervalJson (some precision) observe.signedMoment.result.toOption identity),
      ("allowance", blendIntervalJson row.precision row.budget identity),
      ("unbudgeted_residual", blendIntervalJson row.precision row.unbudgeted row.identity),
      ("budget_residual", blendIntervalJson row.precision row.residual row.identity),
      ("output_words", stateWords row.output), ("density", toJson (rationalString row.density)),
      ("pressure", toJson (rationalString row.pressure))]
  let lowCells := Array.ofFn fun i : Fin c.mesh.cells =>
    lowSeedCellJson i.val lowChecked[i] weakChecked[i]
  let inputDigest := CaseFile.Sha256.hash (statesJson data.base.input).compress.toUTF8
  let low := Json.mkObj [("status", toJson "verified"), ("dt_word", toJson (CaseFile.word step)),
    ("input_sha256", toJson inputDigest), ("cells", .arr lowCells)]
  let patchRows ← (List.finRange c.patches.size).toArray.mapM fun i => do
    let some (f, paired, charge, physical) := patches[i.val]?
      | throw { reason := "missing-blend-reconstruction-patch" }
    return Json.mkObj [("patch", toJson c.patches[i].name), ("conserved_transfer", exactStateJson f),
      ("paired_entropy", intervalJson paired), ("direct_charge", intervalJson charge),
      ("physical_advective_reference", intervalJson physical)]
  return Json.mkObj [("schema_version", toJson (1 : Nat)), ("status", toJson (if active then "blended" else "fallback")),
    ("requested", toJson "blend-reconstruction"), ("applied", toJson (if active then "face-blended" else "first-order")),
    ("failure", failure), ("time_word", toJson (CaseFile.word time)), ("dt_word", toJson (CaseFile.word step)),
    ("gamma_word", toJson (CaseFile.word c.gamma)), ("sample_weights", toJson (weights.map rationalString)),
    ("raw_samples", Json.mkObj [("columns", toJson "raw_column_samples"), ("rows", toJson "raw_row_samples")]),
    ("plan_ref", .null), ("selection_reason", toJson selection), ("low_seed_check", low),
    ("interior", .arr inside), ("boundary", .arr outside), ("cells", .arr cells), ("patches", .arr patchRows),
    ("endpoint_speed_evidence", .arr (lowEvidence ++ highEvidence)), ("trials", .arr probes)]

private def reconstructionFailureAt (site : MeanBudgetSite) (problem : FaceFailure) : FaceFailure :=
  { problem with evidence := { problem.evidence with meanBudget := problem.evidence.meanBudget.map fun observation =>
    { observation with site } } }

private def terminalReconstructionFailure (failure : FaceFailure × Json) : FaceFailure :=
  let (problem, comparison) := failure
  { problem with evidence := { problem.evidence with meanBudget := problem.evidence.meanBudget.map fun observation =>
    { observation with operands := observation.operands.setObjVal! "trial_comparison" comparison } } }

private def erasedTrialFailure (failure : Option (FaceFailure × Json)) : Option FaceFailure :=
  failure.map Prod.fst

theorem reconstructionTrialPair_erases {α : Type} (outcome : Except FaceFailure α) (comparison : Json) :
    ((outcome.mapError (fun problem => (problem, comparison))).mapError Prod.fst) = outcome := by
  cases outcome <;> rfl

theorem reconstructionTerminalFailure_location (problem : FaceFailure) (comparison : Json) :
    let published := terminalReconstructionFailure (problem, comparison)
    published.reason = problem.reason ∧ published.cell = problem.cell ∧ published.node = problem.node := by
  exact ⟨rfl, rfl, rfl⟩

def prepareReconstructionBlendStage {q : Nat} (c : PhysicalConfig) (sites : PhysicalSites c.mesh q)
    (lift : Cells Float c.mesh.cells → Except String (PhysicalSamples NativeState q))
    (select : FaceModel → FaceSelector Speed) (integrate : FaceIntegration q)
    (weights : Array ℚ) (lobatto : Bool) (dt : Option Float) (selectionJson : Speed → String × Json)
    (record : Bool := false) :
    NativeFacePreparation c (IntegratedFace c.mesh.cells q (InteriorNode Speed))
      (IntegratedFace c.mesh.cells q (BoundaryNode Speed)) (RadialSelection (q := q)) :=
  fun model label time u => do
    let fail (problem : FaceFailure) : StageFailure := ⟨problem, label, none, false⟩
    let raw ← preparePhysicalSamples c lift model label u
    let means ← (decodedCells u).mapError fail
    let input ← (Vector.ofFnM (inputBudget raw weights means)).mapError fail
    let high ← (inspectPhysicalFaces c sites raw select integrate onlyHighUnavailable model label time)
      |>.mapError (locatedStage .high)
    let lowSamples ← preparePhysicalSamples c
      (pure ∘ piecewiseConstantSamples (q := q) c.dimension lobatto) model label u
    let low ← (inspectPhysicalFaces c sites lowSamples select integrate (fun _ => false) model label time)
      |>.mapError (locatedStage .low)
    let (lowIn, lowOut) ← low.mapError (locatedStage .low)
    let (highIn, highOut, failure) := match high with
      | .ok (inside, outside) => (inside, outside, none)
      | .error unavailable => (lowIn, lowOut, some unavailable)
    let applied (factors : FaceFactors c.mesh.inside c.mesh.outside) :=
      (Vector.ofFn fun f => combinedFace (factors.get (.inl f)) lowIn[f] highIn[f],
        Vector.ofFn fun f => combinedFace (factors.get (.inr f)) lowOut[f] highOut[f])
    let highFailure := failure.elim .null (locatedJson c)
    let some step := dt
      | let (inside, outside) := applied (FaceFactors.uniform c.mesh.inside c.mesh.outside 1)
        return (inside, outside, ⟨raw, raw, #[], some (Json.mkObj [("high_failure", highFailure)])⟩)
    let base ← (prepareLocalBase c u (endpointTransfer lowIn lowOut) step).mapError fail
    let weak ← (prepareWeakBudget c u base.lowState lowIn lowOut lowSamples record).mapError fail
    let weakResult := if record then (checkWeakSeedEvidenceWithCacheRecorded weak base.step weights).map Prod.snd
      else checkWeakSeedEvidence weak base.step weights
    let weakChecked ← weakResult.mapError fun (cell, problem) =>
      let detailed := if record then
        withWeakMeanRefusal weak .reconstructionLowWeak step time weights u base.lowState
          lowIn lowOut lowSamples cell problem
        else problem
      ⟨{ detailed with cell := some cell.val }, label, none, false⟩
    let data ← (prepareTrial c base input lowIn highIn lowOut highOut record).mapError fail
    unless data.validateAnchors do throw (fail { reason := "inadmissible-blend-reconstruction-anchor" })
    let zero := FaceFactors.uniform c.mesh.inside c.mesh.outside 0
    let lowChecked ← Vector.ofFnM fun i : Fin c.mesh.cells => do
      let original := input[i]
      let constant := { original with samples := Vector.replicate weights.size original.mean }
      let atCell (problem : FaceFailure) : StageFailure :=
        ⟨{ problem with cell := some i.val }, label, none, false⟩
      (constant.validate c.gammaExact).mapError atCell
      let (row, appliedWords) ← (if record then data.checkCellRecorded zero constant i
        else (data.checkCell zero constant i).map (·, none)) |>.mapError atCell
      if let some reason := row.reason then
        let problem := if record then
          withReconstructionCellRefusal data zero constant (Array.replicate weights.size u[i])
            .reconstructionConstantLow label time i row appliedWords { reason }
          else { reason }
        throw (atCell problem)
      unless row.unbudgeted.isSome && row.budget.any (fun box => box.lo == 0 && box.hi == 0) do
        throw (atCell { reason := "missing-zero-credit-residual" })
      unless nativeWords row.output == nativeWords base.lowState[i] do
        throw (atCell { reason := "blend-low-update-disagrees-with-scatter" })
      return row
    let sampleWords (cell : Fin c.mesh.cells) :=
      let columns := (raw.columns[cell.val]?.map (·.toArray)).getD #[]
      let rows := (raw.rows[cell.val]?.map (·.toArray)).getD #[]
      recordedSampleValues (columns ++ rows)
    let check := fun factors => do
      let (candidate, observation) ← checkReconstructionTrial data factors label none time
        (if record then some sampleWords else none)
      let phase : MeanBudgetSite := if factors.interior.toArray.all (· == 0) && factors.boundary.toArray.all (· == 0)
        then .reconstructionSearchBaseline else .reconstructionSelected
      return (candidate.mapError (fun problem => (reconstructionFailureAt phase problem, observation)),
        observation)
    let selectionResult : FaceFactors c.mesh.inside c.mesh.outside ×
      Array (Fin c.mesh.cells × ReconstructionCellCheck) × Array Json × String ← (do
      if failure.isSome then
        let factors := FaceFactors.uniform c.mesh.inside c.mesh.outside 0
        let (candidate, _) ← check factors
        let accepted ← candidate.mapError fun (problem, receipt) =>
          terminalReconstructionFailure (reconstructionFailureAt .reconstructionHighUnavailable problem, receipt)
        return (factors, accepted, (#[] : Array Json), "high-unavailable")
      let chosen ← faceFactorPassObserving check
        (fun factors face => do
          let (cell, report) ← checkReconstructionTrial data factors label (some face)
          return ((cell.map (fun _ => ())).mapError (·, report), report)) (pure ()) terminalReconstructionFailure
      let whole := trialJson (c := c) none 1 (erasedTrialFailure chosen.choice.highFailure) chosen.whole
      let mut probes := #[whole]
      for (probe, observations) in chosen.choice.probes.zip chosen.localObservations do
        for (trial, observation) in probe.trials.zip observations do
          probes := probes.push (trialJson (some probe.face) trial.value (erasedTrialFailure trial.failure) observation)
      let factors := chosen.choice.factors
      let positive := factors.interior.toArray.any (0 < ·) || factors.boundary.toArray.any (0 < ·)
      let selection := if !positive then "all-zero-certified"
        else if chosen.choice.highFailure.isNone then "all-high" else "face-limited"
      return (factors, chosen.choice.full, probes, selection)).mapError fail
    let (factors, checked, probes, selection) := selectionResult
    let (inside, outside) := applied factors
    let words := checked.map fun (_, row) => nativeWords row.output
    let visit ← (nativeReceipt data sites selectionJson time step weights factors
      lowIn highIn lowOut highOut checked weakChecked lowChecked probes selection highFailure).mapError fail
    let proof := Json.mkObj [("candidate_words", toJson words), ("visit", visit)]
    let actual := if selection == "high-unavailable" || selection == "all-zero-certified" then lowSamples else raw
    return (inside, outside, { applied := actual, raw, corrections := #[], blendEvidence := some proof })

end CFDLean.Exec.FV.Contracts.EulerHO
