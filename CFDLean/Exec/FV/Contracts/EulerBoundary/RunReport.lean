import CFDLean.Exec.FV.Contracts.EulerBoundary.Diagnostics
import CFDLean.Exec.FV.Contracts.EulerBoundary.Window

/-! Record the computed states and the patch ledgers without conflating the two arithmetics. -/

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Lean
open Mesh2D (Values Area)

structure RunFailure where
  step : Nat
  stage : StageFailure
  covered : Option Json := none

private def runFail (step : Nat) (reason : String) : RunFailure :=
  { step, stage := { problem := { reason }, label := 0 } }

private def weight (method : EulerFace.Method) (label : Nat) : ℚ :=
  if method == .fe then 1 else if label == 3 then 2/3 else 1/6

private def tensorGeometryJson (c : PhysicalConfig)
    (geometry : LogicalTensorGeometry c.mesh.cells c.mesh.inside c.mesh.outside) : Json :=
  let pair := fun (p : Area ℚ) => toJson [toString p.1, toString p.2]
  let frame := geometry.frame.elim .null fun f =>
    Json.mkObj [("origin", pair f.origin), ("column", pair f.column), ("row", pair f.row),
      ("determinant", toJson (toString f.determinant))]
  let location cell offset :=
    Json.mkObj [("cell", toJson (Fin.val cell)), ("side", toJson (geometry.rawSide cell offset).val),
      ("reverse_transverse_nodes", toJson (decide (offset.val ≥ 2)))]
  let quad := geometry.quad.checked
  Json.mkObj [("frame", frame), ("corner_offsets", toJson (geometry.cornerOffsets.toArray.map Fin.val)),
    ("logical_volumes", toJson (geometry.mesh.volume.toArray.map toString)),
    ("chart_shear", toJson (toString geometry.chart.val.shear)),
    ("logical_columns", toJson (geometry.chart.val.columns.map toString)),
    ("logical_rows", toJson (geometry.chart.val.rows.map toString)),
    ("interior", .arr (Array.ofFn fun f : Fin c.mesh.inside =>
      let edge := geometry.mesh.interior[f]
      Json.mkObj [("face", toJson f.val), ("owner", location edge.owner (quad.ownerSide f)),
        ("neighbor", location edge.neighbor (quad.neighborSide f)), ("logical_area", pair edge.area)])),
    ("boundary", .arr (Array.ofFn fun f : Fin c.mesh.outside =>
      let (owner, area) := geometry.mesh.boundary[f]
      Json.mkObj [("face", toJson f.val), ("patch", toJson (c.patch f).name),
        ("owner", location owner (quad.outsideSide f)), ("logical_area", pair area),
        ("logical_midpoint", pair geometry.quad.samples[f])]))]

def meshConfigJson (c : PhysicalConfig) : Json :=
  let mesh := c.mesh.native
  let pair := fun (a : Area Float) => [CaseFile.word a.1, CaseFile.word a.2]
  let body := Json.mkObj [
    ("dimension", toJson c.dimension),
    ("volumes", toJson (mesh.volume.toArray.map CaseFile.word)),
    ("centres", toJson (c.mesh.centres.toArray.map pair)),
    ("line_faces", toJson (c.mesh.lineFaces.map CaseFile.word)),
    ("vertices", toJson (c.mesh.nativePolygons.map (·.map (·.map pair)))),
    ("inside", .arr (mesh.interior.toArray.map fun f => Json.mkObj [
      ("owner", toJson f.owner.val), ("neighbour", toJson f.neighbor.val), ("area_words", toJson (pair f.area))])),
    ("outside", .arr (Array.ofFn fun f : Fin c.mesh.outside =>
      let (owner, area) := mesh.boundary[f]
      Json.mkObj [("owner", toJson owner.val), ("patch", toJson (c.patch f).name),
        ("area_words", toJson (pair area)), ("sample_words", toJson (pair c.mesh.sampling[f]))]))]
  c.mesh.tensorGeometry.elim body (fun geometry =>
    body.setObjVal! "tensor_geometry" (tensorGeometryJson c geometry))

def meshJson (c : PhysicalCase) : Json := meshConfigJson c.config

def nativeComponentLedger (c : PhysicalConfig) (input output : Cells Float c.mesh.cells)
    (step : Rat) (visits : Array (Rat × Values (CartesianEuler.State Float) c.mesh.outside)) : Except FaceFailure Json := do
  let before := amounts c.mesh.exact.volume (← decodedCells input)
  let after := amounts c.mesh.exact.volume (← decodedCells output)
  let zero := Vector.replicate 4 (0 : ℚ)
  let mut total := zero
  let mut scale := zero
  let mut integrated := c.patches.map (fun _ => zero)
  for (weight, words) in visits do
    let transfer ← decodedCells words
    let coefficient := step * weight
    let patches := patchTransfersFor c transfer
    for p in List.finRange patches.size do
      let flux := patches[p]
      total := Vector.zipWith (· + ·) total (flux.map (coefficient * ·))
      scale := Vector.zipWith (· + ·) scale (flux.map (fun value => coefficient * |value|))
      integrated := integrated.modify p.val (fun old => Vector.zipWith (· + ·) old (flux.map (coefficient * ·)))
  let defect := Vector.zipWith (· + ·) (Vector.zipWith (· - ·) after before) total
  let normalized := Vector.ofFn fun k : Fin 4 =>
    |defect[k]| / (1 + |before[k]| + |after[k]| + scale[k])
  unless normalized.toArray.all (· ≤ 1 / 68719476736) do
    throw { reason := "native-component-budget-exceeded" }
  return Json.mkObj [
    ("level", toJson "binary64-diagnostic"),
    ("amount_before", exactValues before), ("amount_after", exactValues after),
    ("signed_component_defect", exactValues defect), ("normalized_component_defect", exactValues normalized),
    ("integrated_transfers_by_patch", .arr (integrated.map exactValues))]

private def nativeLedger (c : PhysicalCase) (input output : Cells Float c.mesh.cells)
    (visits : Array (NativeVisit c.mesh)) : Except FaceFailure Json :=
  nativeComponentLedger c.config input output c.dtExact (visits.filterMap fun
    | .forward stage => some (weight c.method stage.label, stage.outside.map (·.transfer))
    | .blend _ _ => none)

private def nativeTotals (c : PhysicalCase) (u : Cells Float c.mesh.cells) : Json :=
  let sums := (List.finRange c.mesh.cells).foldl (fun (mass, eta) i =>
    let q := u[i]
    let rho := q[0]
    let volume := c.mesh.native.volume[i]
    let p := Mesh2D.Euler.pressure c.gamma q.get
    (mass + volume*rho, eta - volume*rho*(Float.log p - c.gamma*Float.log rho))) (0, 0)
  Json.mkObj [("mass_word", toJson (CaseFile.word sums.1)), ("entropy_word", toJson (CaseFile.word sums.2))]

private def nativeVisitJson (c : PhysicalCase) : NativeVisit c.mesh → Json
  | .forward stage => nativeForwardJson c stage
  | .blend label output => Json.mkObj ([("label", toJson label), ("kind", toJson "blend")] ++
      if c.empirical then [] else [("output_words", statesJson output)])

private def rangeJson (lo hi : ℚ) : Json :=
  Json.mkObj [("lower", toJson (toString lo)), ("upper", toJson (toString hi))]

private abbrev CheckedEntropyStage (c : PhysicalCase) :=
  Σ stage : ReferenceForward c.mesh, StageEntropies c stage

private def certifiedUpper (c : PhysicalCase) (final : Cells ℚ c.mesh.cells)
    (stages : Array (CheckedEntropyStage c)) : Except StageFailure (ℚ × ℚ) := do
  let invalid : StageFailure := ⟨{ reason := "reference-entropy-chain-mismatch" }, 0, none, false⟩
  match c.method with
  | .fe =>
    let some entry := stages[0]? | throw invalid
    let stage := entry.1
    let bounds := entry.2
    unless stages.size == 1 && stage.label == 0 && stage.gamma == c.gammaExact &&
      stage.dt == c.dtExact && stage.output == final do throw invalid
    let report := referenceFE_budgetUpper c stage bounds
    return (report.remainder, report.dissipation)
  | .ssprk3 =>
    let some a := stages[0]? | throw invalid
    let some b := stages[1]? | throw invalid
    let some d := stages[2]? | throw invalid
    let first := a.1
    let second := b.1
    let third := d.1
    unless stages.size == 3 && first.label == 0 && second.label == 1 && third.label == 3 do
      throw invalid
    let some checked := checkSSPStageChain c.mesh c.gammaExact c.dtExact first second third final |
      throw invalid
    let report := referenceSSP_budgetUpper c checked.down a.2 b.2 d.2
    return (report.remainder, report.dissipation)

private def referenceLedger (c : PhysicalCase) (final : Cells ℚ c.mesh.cells)
    (visits : Array (ReferenceVisit c.mesh)) : Except StageFailure Json := do
  let mut stages := #[]
  let mut initialEntropy := none
  let mut lower := c.patches.map fun _ => (0 : ℚ)
  let mut upper := c.patches.map fun _ => (0 : ℚ)
  let mut checked : Array (CheckedEntropyStage c) := #[]
  for visit in visits do
    match visit with
    | .blend label state => stages := stages.push (Json.mkObj [
        ("label", toJson label), ("output_sha256", toJson (exactDigest state))])
    | .forward stage =>
      let evidence ← referenceEntropies c stage
      if stage.label == 0 then initialEntropy := some evidence.before.box
      let w := weight c.method stage.label
      for p in List.finRange evidence.boundary.size do
        let box := evidence.boundary[p].2.box
        lower := lower.modify p.val (· + c.dtExact*w*box.lo)
        upper := upper.modify p.val (· + c.dtExact*w*box.hi)
      unless evidence.boundary.size == c.patches.size &&
        evidence.boundary.map (fun entry => entry.1.val) == Array.range c.patches.size do
        throw ⟨{ reason := "reference-patch-order-mismatch" }, stage.label, none, false⟩
      checked := checked.push ⟨stage, evidence⟩
      let record ← referenceStageJson c stage evidence
      stages := stages.push record
  let some before := initialEntropy | throw ⟨{ reason := "missing-reference-stage" }, 0, none, false⟩
  let (remainder, dissipation) ← certifiedUpper c final checked
  let computed : Except E1.Interval.Failure (Nat × E1.Interval.Dyadic) := match exactEntropy 160 64 c final with
    | .ok q => .ok (160, q)
    | .error _ => (exactEntropy 320 128 c final).map (fun q => (320, q))
  let (precision, after) ← computed.mapError fun _ =>
    ⟨{ reason := "interval-inconclusive-entropy-output" }, 0, none, false⟩
  return Json.mkObj [
    ("level", toJson "per-step-real"),
    ("stages", .arr stages), ("output_sha256", toJson (exactDigest final)),
    ("entropy_at_final_precision_bits", toJson precision),
    ("entropy_at_final", boundsJson after),
    ("integrated_patch_entropy", .arr (Array.zipWith rangeJson lower upper)),
    ("observed_entropy_balance", rangeJson
      (after.lo-before.hi+lower.foldl (· + ·) 0) (after.hi-before.lo+upper.foldl (· + ·) 0)),
    ("remainder_upper", toJson (toString remainder)),
    ("dissipation_lower", toJson (toString dissipation)),
    ("certified_entropy_balance_upper", toJson (toString (remainder - c.dtExact*dissipation)))]

def reportCap : Nat := 64 * 1024 * 1024

private def runPayload (c : PhysicalCase) (caseSha binarySha meshSha : String) (geom window : Json)
    (native : Cells Float c.mesh.cells) (nativeTime : Float) (exactTime : ℚ)
    (count : Nat) (records : Array Json) : Json :=
  Json.mkObj [
    ("case_sha256", toJson caseSha), ("executable_sha256", toJson binarySha),
    ("mesh_sha256", toJson meshSha), ("mesh", geom),
    ("gamma_word", toJson (CaseFile.word c.gamma)), ("method_requested", toJson c.method.name),
    ("method_used", toJson c.method.name), ("reconstruction_requested", toJson "first-order"),
    ("reconstruction_used", toJson "first-order"), ("flux", toJson "rusanov"),
    ("boundary_policy", toJson "euler-physical-v1"),
    ("patches", toJson (c.patches.map (·.name))), ("evidence", toJson (if c.empirical then "empirical" else "per-step-real")),
    ("prefix", toJson count), ("time_word", toJson (CaseFile.word nativeTime)),
    ("time_exact", toJson (toString exactTime)), ("window", window),
    ("initial_words", statesJson c.initial), ("final_words", statesJson native),
    ("initial_diagnostics", nativeTotals c c.initial), ("final_diagnostics", nativeTotals c native),
    ("steps", .arr records)]

private def envelope (status traceSha : String) (payload : Json) : Json :=
  Json.mkObj [
    ("schema_version", toJson (1 : Nat)), ("status", toJson status),
    ("trace_sha256", toJson traceSha), ("run", payload)]

def runReportWithCap (limit : Nat) (c : PhysicalCase) (caseSha binarySha : String) :
    Except RunFailure Json := do
  let window ← (checkWindow c).mapError (runFail 0)
  let geom := meshJson c
  let geometryBytes := geom.compress.toUTF8
  let meshSha := CaseFile.Sha256.hash geometryBytes
  let payload := runPayload c caseSha binarySha meshSha
  let encode := fun state t exact (records : Array Json) status =>
    let run := payload geom window state t exact records.size records
    envelope status (CaseFile.Sha256.hash run.compress.toUTF8) run
  let mut native := c.initial
  let mut nativeTime := (0 : Float)
  let mut exactTime := (0 : ℚ)
  let mut records := #[]
  let mut recordBytes := 0
  for step in [:c.steps] do
    let completed := do
      let input := native
      let (output, trace) ← (nativeStep c nativeTime input).mapError fun stage =>
        ({ step, stage } : RunFailure)
      let reference ← if c.empirical then pure Json.null else do
        let (final, referenceTrace) ← (referenceStep c exactTime input trace).mapError fun stage =>
          { step, stage }
        (referenceLedger c final referenceTrace).mapError fun stage => { step, stage }
      let nativeBalance ← (nativeLedger c input output trace).mapError fun error =>
        { step, stage := ⟨error, 0, none, false⟩ }
      let record := Json.mkObj [
        ("step", toJson step), ("start_time_word", toJson (CaseFile.word nativeTime)),
        ("start_time_exact", toJson (toString exactTime)), ("dt_word", toJson (CaseFile.word c.dt)),
        ("native", Json.mkObj [("stages", .arr (trace.map (nativeVisitJson c))), ("ledger", nativeBalance)]),
        ("reference", reference)]
      let nextTime := nativeTime + c.dt
      let nextExact := exactTime + c.dtExact
      unless E1.value nextTime == some nextExact do throw (runFail step "clock-word-mismatch")
      let nextCount := records.size + 1
      -- The geometry placeholder is four bytes. The two SHA-256 encodings have equal length.
      let emptyRun := payload Json.null window output nextTime nextExact nextCount #[]
      let headerSize := (envelope "partial" meshSha emptyRun).compress.utf8ByteSize
      let nextBytes := recordBytes + record.compress.utf8ByteSize + (if records.isEmpty then 0 else 1)
      unless headerSize - 4 + geometryBytes.size + nextBytes ≤ limit do
        throw (runFail step "report-limit")
      return (output, record, nextTime, nextExact, nextBytes)
    match completed with
    | .error failure =>
      if records.isEmpty then throw failure
      throw { failure with covered := some (encode native nativeTime exactTime records "partial") }
    | .ok (output, record, nextTime, nextExact, nextBytes) =>
      records := records.push record
      native := output
      nativeTime := nextTime
      exactTime := nextExact
      recordBytes := nextBytes
  let report := encode native nativeTime exactTime records "complete"
  unless report.compress.utf8ByteSize ≤ limit do
    let failure := runFail c.steps "report-limit"
    throw { failure with covered :=
      if records.isEmpty then none else some (report.setObjValAs! "status" "partial") }
  return report

def runReport (c : PhysicalCase) (caseSha binarySha : String) : Except RunFailure Json :=
  runReportWithCap reportCap c caseSha binarySha

end CFDLean.Exec.FV.Contracts.EulerBoundary
