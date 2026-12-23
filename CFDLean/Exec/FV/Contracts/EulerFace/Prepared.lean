import CFDLean.Exec.FV.Contracts.EulerFace.NativeGreedy
import CFDLean.Exec.FV.EulerCompatibility
import CFDLean.Exec.FV.CellRates
import CFDLean.Exec.FV.HighOrderNative
import Std.Data.HashMap

/-! The selected area coefficient is shared by the Rusanov transfer and the ordered cell rates. -/

namespace CFDLean.Exec.FV.Contracts.EulerFace

open FV Mesh2D

inductive SpeedPolicy where
  | endpoints | waveBound | greedy
  deriving DecidableEq, Repr

def SpeedPolicy.name : SpeedPolicy → String
  | .endpoints => "endpoints"
  | .waveBound => "wave-bound"
  | .greedy => "greedy"

structure Route (S : Type) where
  dimension : Nat
  mesh : FV.Mesh Float
  indices : CellIndex mesh
  sides : IncidenceIndex mesh
  faceSlot : mesh.Face → Nat
  areaVector : mesh.Area → Area Float
  model : Model Float mesh.Area S
  coordinates : Components Float S
  asEuler : S → Fin 4 → Float
  endpoint : mesh.Area → S → S → Float
  gamma : Float

open Mesh2D.Euler (state) in
def lineRoute (n : Nat) (dx gamma : Float) (valid : FV1D.EulerState Float → Bool) :
    Route (FV1D.EulerState Float) :=
  let width : Fin n → Float := fun _ => dx
  let model := FV1D.Compatibility.eulerProfileModel gamma Float.sqrt valid
  { dimension := 1
    mesh := Periodic1D.mesh width 1
    indices := Periodic1D.cellIndex width 1
    sides := Periodic1D.incidenceIndex width 1
    faceSlot := Fin.val
    areaVector := fun a => (a, 0)
    model := model
    coordinates := conservedComponents Float 3
    asEuler := fun u => state (u 0) (u 1) 0 (u 2)
    endpoint := model.speed
    gamma := gamma }

def planarRoute {n ni : Nat} (grid : Mesh2D.Mesh Float n ni 0) (topology : Indexed2D.Topology Float n ni 0)
    (gamma : Float) (valid : CartesianEuler.State Float → Bool) : Route (CartesianEuler.State Float) :=
  let model := CartesianEuler.model gamma Float.abs Float.sqrt max valid
  { dimension := 2
    mesh := Indexed2D.mesh grid topology
    indices := Indexed2D.cellIndex grid topology
    sides := Indexed2D.incidenceIndex grid topology
    faceSlot := fun f => match f with | .inl i => i.val | .inr i => Fin.elim0 i
    areaVector := id
    model := model
    coordinates := CartesianEuler.components Float
    asEuler := Vector.get
    endpoint := model.speed
    gamma := gamma }

def fixedSpeed {S Area : Type} (model : Model Float Area S) (coefficient : Float) :
    Model Float Area S :=
  { model with speed := fun _ _ _ => coefficient }

private theorem fixedTransfer {A S : Type} (model : Model Float A S) (area : A) (l r : S) :
    rusanov (fixedSpeed model (model.speed area l r)) Scalar.half area l r =
      rusanov model Scalar.half area l r := rfl

theorem endpointTransfer_agree (gamma area₁ : Float) (area₂ : Area Float)
    (lineValid : FV1D.EulerState Float → Bool) (planarValid : CartesianEuler.State Float → Bool)
    (l r : FV1D.EulerState Float) (u v : CartesianEuler.State Float) :
    let line := FV1D.Compatibility.eulerProfileModel gamma Float.sqrt lineValid
    let planar := CartesianEuler.model gamma Float.abs Float.sqrt max planarValid
    rusanov (fixedSpeed line (line.speed area₁ l r)) Scalar.half area₁ l r =
      rusanov line Scalar.half area₁ l r ∧
    rusanov (fixedSpeed planar (planar.speed area₂ u v)) Scalar.half area₂ u v =
      rusanov planar Scalar.half area₂ u v :=
  ⟨fixedTransfer _ area₁ l r, fixedTransfer _ area₂ u v⟩

structure Selection where
  coefficient : Float
  effectiveSpeed : ℚ
  evidence : FaceEvidence
  precisions : List Nat
  seed : Option WaveChoice := none
  seedPrecisions : List Nat := []
  probes : Array Probe := #[]

structure StageFace (S : Type) where
  owner : Nat
  neighbor : Nat
  area : Area Float
  length : Float
  data : FaceData
  selection : Selection
  transfer : S

structure PreparedStage (S : Type) where
  action : HighOrderNative.Prepared S
  faces : Array (StageFace S)
  localRates : Array Float

def faceReason (reason : FaceRefusal) : String :=
  ((faceControlResult ⟨[], .error reason⟩).1.getObjValAs? String "reason").toOption.getD "face-check-failed"

def waveReason : WaveRefusal → String
  | .gammaDomain => "wave-bound-gamma"
  | .geometry => "invalid-face-geometry"
  | .inadmissibleEndpoint => "inadmissible-endpoint"
  | .vacuum => "wave-bound-vacuum"
  | .ambiguousVacuum => "wave-bound-vacuum-inconclusive"
  | .pressureBudget => "wave-bound-pressure-budget"
  | .speedRounding => "speed-rounding-inconclusive"
  | .interval reason => faceReason (.interval reason)

private def selected {data : FaceData} {length : ℚ} (result : CheckedCoefficient data length) : Selection :=
  ⟨result.word, result.effectiveSpeed, result.evidence, result.precisions, none, [], #[]⟩

structure SelectionRefusal where
  reason : String
  coefficient : Option CheckedCoefficientRefusal := none
  seed : Option WaveChoice := none
  seedPrecisions : List Nat := []

def selectSpeedEvidenceUsing (policy : SpeedPolicy) (data : FaceData) (length : ℚ)
    (endpoint : Unit → Float) (hints : Option (Array ProbeHint))
    (seed : Unit → Except WaveRefusal (WaveChoice × List Nat)) :
    Except SelectionRefusal Selection := do
  let checkedFailure (problem : CheckedCoefficientRefusal) (choice : Option WaveChoice)
      (precisions : List Nat) : SelectionRefusal :=
    ⟨faceReason problem.reason, some problem, choice, precisions⟩
  match policy with
  | .endpoints =>
    let result ← (checkCoefficientEvidence data length (endpoint ())).mapError fun problem =>
      checkedFailure problem none []
    return selected result
  | .waveBound =>
    let (choice, precisions) ← (seed ()).mapError fun reason => { reason := waveReason reason }
    let checked ← (checkCoefficientEvidence data length choice.coefficient).mapError fun problem =>
      checkedFailure problem (some choice) precisions
    return { selected checked with seed := some choice, seedPrecisions := precisions }
  | .greedy =>
    let choice ← match hints with
      | none => (selectGreedyEvidenceUsing data length (seed ())).mapError fun
        | .wave reason => { reason := waveReason reason }
        | .seed seed precisions problem => checkedFailure problem (some seed) precisions
      | some observed => (replayGreedyUsing data length observed (seed ())).mapError fun
        | .wave reason => { reason := waveReason reason }
        | .seed reason => { reason := faceReason reason }
        | .trace => { reason := "face-evidence-mismatch" }
    return { selected choice.selected with
      seed := some choice.seed
      seedPrecisions := choice.seedPrecisions
      probes := choice.probes }

def selectSpeedUsing (policy : SpeedPolicy) (data : FaceData) (length : ℚ) (endpoint : Unit → Float)
    (hints : Option (Array ProbeHint)) (seed : Unit → Except WaveRefusal (WaveChoice × List Nat)) :
    Except String Selection :=
  (selectSpeedEvidenceUsing policy data length endpoint hints seed).mapError (·.reason)

private def selectSpeed (policy : SpeedPolicy) (data : FaceData) (length : ℚ) (endpoint : Unit → Float)
    (hints : Option (Array ProbeHint)) : Except String Selection :=
  selectSpeedUsing policy data length endpoint hints (fun () => waveSeed data length)

def decoded (x : Float) : Except String ℚ := (E1.value x).elim (.error "nonfinite-word") Except.ok

private def unitNormal (area : Area Float) : Except String (Float × Area ℚ) := do
  unless area.1.isFinite && area.2.isFinite do throw "invalid-face-geometry"
  if area.2 == 0 && area.1 != 0 then return (area.1.abs, (if area.1 < 0 then -1 else 1, 0))
  if area.1 == 0 && area.2 != 0 then return (area.2.abs, (0, if area.2 < 0 then -1 else 1))
  throw "invalid-face-geometry"

private abbrev FaceKey := Array UInt64 × Array UInt64 × UInt64 × UInt64

private def prepareFace {S : Type} (route : Route S) (policy : SpeedPolicy) (g : ℚ)
    (traces : route.mesh.Incidence → S) (f : route.mesh.Face)
    (cache : Std.HashMap FaceKey Selection) (hints : Option (Array ProbeHint)) : Except String (StageFace S × Std.HashMap FaceKey Selection) := do
  let .inl neighbor := route.mesh.neighbor f | throw "unsupported-speed-policy-route"
  let pair := facePair (m := route.mesh) (fun (_ : Unit) _ _ u => u) () traces f
  let a := route.mesh.area f
  let area := route.areaVector a
  let (length, normal) ← unitNormal area
  let exactLength ← decoded length
  let left := route.asEuler pair.1
  let right := route.asEuler pair.2
  let l ← (decodeState left).mapError (fun _ => "nonfinite-word")
  let r ← (decodeState right).mapError (fun _ => "nonfinite-word")
  let data : FaceData := ⟨g, normal, 0, l, r⟩
  let reversed := normal.1 < 0 || normal.2 < 0
  let canonical := if reversed then
    { data with normal := (-normal.1, -normal.2), left := r, right := l }
    else data
  let canonicalArea := if reversed then (-area.1, -area.2) else area
  let (first, last) := if reversed then (right, left) else (left, right)
  let key : FaceKey :=
    (Array.ofFn fun i : Fin 4 => (first i).toBits, Array.ofFn fun i : Fin 4 => (last i).toBits,
      canonicalArea.1.toBits, canonicalArea.2.toBits)
  let (selection, cache) ← match cache[key]? with
    | some picked => pure (picked, cache)
    | none => do
      let picked ← selectSpeed policy canonical exactLength (fun _ => route.endpoint a pair.1 pair.2) hints
      pure (picked, cache.insert key picked)
  let model := fixedSpeed route.model selection.coefficient
  let transfer := rusanov model Scalar.half a pair.1 pair.2
  unless (List.finRange route.coordinates.count).all (fun k => (route.coordinates.unpack transfer k).isFinite) do
    throw "nonfinite-transfer"
  return (⟨(route.indices.slot (route.mesh.incidentCell (route.mesh.owner f))).val,
    (route.indices.slot (route.mesh.incidentCell neighbor)).val, area, length, data, selection, transfer⟩, cache)

private def materialize {S : Type} (route : Route S) (field : route.mesh.Cell → S) : Array S :=
  route.mesh.cells.map fun i => route.coordinates.materialize (field i)

def prepareStage {S : Type} (route : Route S) (policy : SpeedPolicy) (states : Array S)
    (hints : Option (Array (Array ProbeHint)) := none) :
    Except String (PreparedStage S) := do
  let m := route.mesh
  unless states.size == m.cells.size && !states.isEmpty do throw "state-shape"
  if let some observed := hints then
    unless observed.size == m.orderedFaces.size do throw "face-coverage-mismatch"
  let g ← decoded route.gamma
  let model := route.model
  let field (c : m.Cell) := states[(route.indices.slot c).val]?.getD model.zero
  let lifted := liftCells (m := m) model route.coordinates firstOrder (fun c => #[c]) field
  let mut cache : Std.HashMap FaceKey Selection := {}
  let mut faces := #[]
  for f in m.orderedFaces do
    unless route.faceSlot f == faces.size do throw "face-order"
    let (picked, updated) ← prepareFace route policy g (lifted.get route.indices route.sides) f cache (hints.bind (·[faces.size]?))
    faces := faces.push picked
    cache := updated
  unless m.cells.all (fun c => (m.measure c).isFinite && 0 < m.measure c) do throw "invalid-cell-volume"
  let coefficient (f : m.Face) := (faces[route.faceSlot f]?.map (·.selection.coefficient)).getD 0
  let rates := cellRates (m := m) route.indices 2 coefficient
  unless rates.toArray.all (fun x => x.isFinite && 0 ≤ x) do throw "invalid-cell-rate"
  let (rate, cell) := maximumCellRate rates
  let sums := scatterSlots model route.indices (fun f => (faces[route.faceSlot f]?.map (·.transfer)).getD model.zero)
  let operation := fvOperator (m := m) model 1 (fun _ _ c => sums[route.indices.slot c])
  let forward := fun dt => materialize route (advanceFV (m := m) model operation 0 dt field)
  return ⟨⟨rate, cell, "Euler face rate", 0, 0, forward⟩, faces, rates.toArray⟩

def blendStates {S : Type} (route : Route S) (a : Float) (l : Array S) (b : Float) (r : Array S) : Array S :=
  let model := route.model
  Array.zipWith (fun x y => route.coordinates.materialize (model.add (model.scale a x) (model.scale b y))) l r

end CFDLean.Exec.FV.Contracts.EulerFace
