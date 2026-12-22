import CFDLean.Exec.FV.Contracts.EulerBoundary.RunReport
import CFDLean.Exec.FV.AffineChart
import CFDLean.Exec.FV.Contracts.EulerFace.Driver

/-! Case discrimination and F9 options shared by the compiled entry points. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Lean CaseFile

def selectsStageCase (json : Json) : Bool :=
  ((json.getObjVal? "evidence").bind Json.getObj?).isOk ||
  ((json.getObjVal? "scheme").bind (·.getObjVal? "correction")).isOk ||
  (((json.getObjVal? "boundary_condition").bind (·.getObjVal? "kind")).bind Json.getStr?).toOption
    == some "euler-physical-v2"

def stageCaseSelected (text : String) : Bool :=
  (Json.parse text).toOption.any selectsStageCase

inductive Correction where
  | none | check | epo | blend | blendReconstruction
  deriving BEq

def Correction.name : Correction → String
  | .none => "none"
  | .check => "check"
  | .epo => "epo"
  | .blend => "blend"
  | .blendReconstruction => "blend-reconstruction"

structure Scheme where
  reconstruction : Reconstruction
  correction : Correction
  speed : Option EulerFace.SpeedPolicy

/-- Validate the introduced selectors before calling the existing reconstruction decoder. -/
def decodeSchemeOptions (json : Json) : D Scheme := do
  let scheme ← obj "$.scheme" json ["reconstruction", "flux", "limiter", "weno_epsilon",
    "correction", "rusanov_speed", "invariant_domain"]
  let _ ← (scheme.get? "flux").mapM (choice (scheme.at "flux") ["rusanov"])
  let explicit ← (scheme.get? "correction").mapM (choice (scheme.at "correction") ["check", "epo", "blend", "blend-reconstruction"])
  let legacy ← (scheme.get? "invariant_domain").mapM fun j => do
    let mode ← obj (scheme.at "invariant_domain") j ["mode"]
    choice (mode.at "mode") ["check"] (← mode.req "mode")
  unless !(explicit.isSome && legacy.isSome) do throw "incompatible-correction-modes"
  let correction := match explicit.or legacy with
    | some "epo" => Correction.epo
    | some "blend" => .blend
    | some "blend-reconstruction" => .blendReconstruction
    | some "check" => .check
    | _ => .none
  let reconstruction ← decodeScheme (Json.mkObj (scheme.kvs.filter fun (key, _) =>
    key != "correction" && key != "rusanov_speed" && key != "invariant_domain"))
  if let .firstOrder := reconstruction then
    unless correction == .none do throw "first-order-correction"
  let speed ← F7Driver.selection (Json.mkObj [("scheme", json)]).compress
  return ⟨reconstruction, correction, speed.map (·.policy)⟩

private def methodOf : String → D FV1D.TimeIntegrator
  | "fe" => pure .forwardEuler
  | "ssprk2" => pure .ssprk2
  | "ssprk3" => pure .ssprk3
  | _ => throw "invalid-f9-integrator"

def stageTableau {α : Type} [Scalar α] [OfNat α 1] : FV1D.TimeIntegrator → ShuOsherTableau α
  | .forwardEuler => feTableau
  | .ssprk2 => ssprk2Tableau 1
  | .ssprk3 => ssprk3Tableau 1

inductive Schedule where
  | steps (dt : Float) (count : Nat) (cflMax : Float)
  | cfl (options : Time)

def decodeSchedule (json : Json) : D (FV1D.TimeIntegrator × Schedule) := do
  if (json.getObjVal? "dt").isOk then
    let time ← obj "$.time" json ["integrator", "policy", "dt", "steps", "cfl_max"]
    let _ ← (time.get? "policy").mapM (choice (time.at "policy") ["fixed"])
    let method ← methodOf (← str (time.at "integrator") (← time.req "integrator"))
    let dt ← positive (time.at "dt") (← time.req "dt")
    let steps ← natAtLeast (time.at "steps") 1 (← time.req "steps")
    let cflMax ← positive (time.at "cfl_max") (← time.req "cfl_max")
    unless cflMax ≤ 1 do throw "invalid-f9-cfl"
    return (method, .steps dt steps cflMax)
  else
    let time ← decodeTime json
    checkContractCfl time
    return (← methodOf time.integrator, .cfl time)

inductive StageProfile where
  | stage | spatial | compact
  deriving BEq

def StageProfile.evidence : StageProfile → String
  | .stage => "f9-stage-v1"
  | .spatial => "f9-spatial-v1"
  | .compact => "f9-stage-compact-v1"

def StageProfile.diskLimit : StageProfile → Nat
  | .stage | .compact => EulerBoundary.reportCap + 1
  | .spatial => 384 * 1024 * 1024

def withinStageLimit (limit payloadBytes : Nat) : Bool :=
  payloadBytes + 1 ≤ limit

def StageProfile.indexedLimit : StageProfile → Nat
  | .stage | .compact => 256
  | .spatial => 128 * 128

def requestedStageProfile (json : Json) : StageProfile :=
  let evidence := ((json.getObjVal? "evidence").bind (·.getObjVal? "kind") |>.bind Json.getStr?).toOption
  if evidence == some StageProfile.spatial.evidence then .spatial
  else if evidence == some StageProfile.compact.evidence then .compact
  else .stage

def physicalStageKind (root : Obj) (profile : StageProfile) : D String := do
  let boundary ← root.req "boundary_condition"
  let kind ← (← boundary.getObjVal? "kind").getStr?
  let permitted := if profile == .spatial then kind == "euler-physical-v2"
    else kind == "euler-physical-v2" || kind == "copy-owner"
  unless permitted do throw "f9-physical-schema"
  if let some raw := root.get? "evidence" then
    let evidence ← obj (root.at "evidence") raw ["kind"]
    let _ ← choice (evidence.at "kind") [profile.evidence] (← evidence.req "kind")
  else if kind == "euler-physical-v2" then
    throw "f9-stage-evidence-required"
  if (root.get? "measurement").isSome then throw "f9-measurement-window"
  return kind

structure PhysicalOptions where
  config : EulerBoundary.PhysicalConfig
  initial : Mesh2D.Values (CartesianEuler.State Float) config.mesh.cells
  scheme : Scheme
  method : FV1D.TimeIntegrator
  schedule : Schedule
  profile : StageProfile := .stage
  chart : Option AffineChart := none
  expansion : Option Nat := none
  expandAll : Bool := false

private def prepareStudyChart (header : EulerBoundary.PhysicalHeader) : D AffineChart := do
  let some vertices := header.mesh.exactVertices | throw "f9-spatial-chart-required"
  let some chart := (header.mesh.tensorGeometry.map (·.chart.val)).orElse
      (fun _ => (inferAffineChart vertices.toArray).map (·.val)) | throw "f9-spatial-chart-required"
  unless chart.columns.size ≤ 129 && chart.rows.size ≤ 129 do throw "f9-spatial-chart-scope"
  return chart

def decodePhysicalStageWith (dimension : Nat) (profile : StageProfile) (json : Json) :
    D PhysicalOptions := do
  let root ← obj "$" json ["schema_version", "description", "constants", "model", "mesh",
    "initial_condition", "boundary_condition", "scheme", "time", "evidence", "measurement"]
  let kind ← physicalStageKind root profile
  if profile == .spatial && dimension != 2 then throw "f9-spatial-requires-indexed-plane"
  let firstOrder := (root.get? "scheme" >>= fun raw =>
    (raw.getObjVal? "reconstruction" >>= Json.getStr?).toOption) == some "first-order"
  let header ← if profile != .spatial && firstOrder then
    EulerBoundary.decodeFirstOrderStageHeader dimension root kind profile.indexedLimit
  else
    let validTensorRequest := profile == .spatial || (root.get? "scheme" >>= fun raw =>
      (raw.getObjVal? "reconstruction" >>= Json.getStr?).toOption).any
        (fun name => name == "muscl" || name == "weno-js5")
    if dimension == 2 && validTensorRequest then
      EulerBoundary.decodeTensorStageHeader dimension root kind profile.indexedLimit
    else EulerBoundary.decodePhysicalHeaderWithLimit dimension root kind profile.indexedLimit
  let scheme ← decodeSchemeOptions (← root.req "scheme")
  let (method, schedule) ← decodeSchedule (← root.req "time")
  if profile == .spatial then
    match method, schedule with
    | .forwardEuler, .steps _ 1 _ => pure ()
    | _, _ => throw "f9-spatial-requires-one-prescribed-fe"
  let chart ← if profile == .spatial then some <$> prepareStudyChart header else pure none
  let initial ← header.decodeInitial root
  return ⟨header.toPhysicalConfig, initial, scheme, method, schedule, profile, chart, none, false⟩

def decodePhysicalStage (dimension : Nat) (json : Json) : D PhysicalOptions :=
  decodePhysicalStageWith dimension .stage json

end CFDLean.Exec.FV.Contracts.EulerHO
