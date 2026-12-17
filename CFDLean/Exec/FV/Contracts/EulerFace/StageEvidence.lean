import CFDLean.Exec.E1.ExactStep
import CFDLean.Exec.FV.Contracts.EulerFace.Prepared
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerSSPEntropy

/-! Native replay and the associated exact one-step FE/SSPRK3 reference. -/

namespace CFDLean.Exec.FV.Contracts.EulerFace

open FV Mesh2D Multidimensional
open scoped CFDLean.Exec.E1 BigOperators

theorem selectedEulerFE_entropy {I : Type} [Fintype I] (faces : EulerCellFaces I 4)
    {g factor : ℝ} (gamma : 1 < g) {u : RealState} (initial : u ∈ Blocks.euler2DDomain g)
    (time : 0 ≤ factor) (lengths : ∀ i, 0 ≤ faces.length i) (speeds : ∀ i, 0 < faces.rate i)
    (cfl : ∑ i, faces.weight factor i ≤ 1) (closure : ∑ i, faces.length i • faces.physical i u = 0)
    (entropyClosure : ∑ i, faces.length i * faces.normalFlux i u = 0)
    (verified : ∀ i, RusanovFaceEntropy (Blocks.euler2DDomain g) (physicalEulerEntropy g)
      (faces.physical i) (faces.normalFlux i) (faces.rate i) u (faces.neighbor i)) :
    faces.advance factor u ∈ Blocks.euler2DDomain g ∧ physicalEulerEntropy g (faces.advance factor u) ≤
      physicalEulerEntropy g u - factor * ∑ i, faces.length i *
        rusanovEntropyFlux (physicalEulerEntropy g) (faces.normalFlux i) (faces.rate i) u (faces.neighbor i) :=
  faces.advance_entropy factor u (physicalEulerEntropy_convex gamma) initial time lengths speeds cfl
    closure entropyClosure verified

theorem selectedEulerSSP_entropy {g : ℝ} (gamma : 1 < g) {u u₁ u₂ u₄ : RealState}
    (initial : u ∈ Blocks.euler2DDomain g) (secondDomain : u₂ ∈ Blocks.euler2DDomain g)
    (lastDomain : u₄ ∈ Blocks.euler2DDomain g) {loss₀ loss₁ loss₃ : ℝ}
    (first : physicalEulerEntropy g u₁ ≤ physicalEulerEntropy g u - loss₀)
    (second : physicalEulerEntropy g u₂ ≤ physicalEulerEntropy g u₁ - loss₁)
    (third : physicalEulerEntropy g u₄ ≤
      physicalEulerEntropy g ((3/4 : ℝ) • u + (1/4 : ℝ) • u₂) - loss₃) :
    let out := (1/3 : ℝ) • u + (2/3 : ℝ) • u₄
    out ∈ Blocks.euler2DDomain g ∧ physicalEulerEntropy g out ≤
      physicalEulerEntropy g u - (loss₀ + loss₁)/6 - (2/3) * loss₃ :=
  eulerSSP_localBalance (physicalEulerEntropy_convex gamma) initial secondDomain lastDomain first second third

inductive Method where
  | fe | ssprk3
  deriving DecidableEq, Repr

def Method.name : Method → String
  | .fe => "forward-euler"
  | .ssprk3 => "ssprk3"

def Method.tableau {α : Type} [Scalar α] [OfNat α 1] : Method → ShuOsherTableau α
  | .fe => feTableau
  | .ssprk3 => ssprk3Tableau 1

structure NativeStage (S : Type) where
  input : Array S
  output : Array S
  prepared : PreparedStage S

def replayNativeStep {S : Type} (route : Route S) (policy : SpeedPolicy) (method : Method)
    (dt : Float) (input : Array S) (first : Option (PreparedStage S) := none)
    (hints : Option (Array (Array (Array ProbeHint))) := none) :
    Except String (Array S × Array (NativeStage S)) :=
  (runTableau (M := StateT (Array (NativeStage S)) (Except String)) (method.tableau (α := Float))
    (T := Unit) (fun _ _ _ => ()) (fun _ _ _ states => do
      let seen ← get
      let cache := if seen.isEmpty then first else none
      let prepared ← liftM <| match cache with
        | some stored => pure stored
        | none => prepareStage route policy states (hints.bind (·[seen.size]?))
      let out := prepared.action.forward dt
      modify fun records => records.push ⟨states, out, prepared⟩
      pure out)
    (fun _ a l b r => pure (blendStates route a l b r)) () () input).run #[]

private def exactMesh {S : Type} (route : Route S) (volumes : Array ℚ)
    (areas : Array (Area ℚ)) : Mesh ℚ where
  Cell := route.mesh.Cell
  Face := route.mesh.Face
  Edge := route.mesh.Edge
  Node := route.mesh.Node
  Incidence := route.mesh.Incidence
  Point := route.mesh.Point
  Area := Area ℚ
  BoundaryTag := route.mesh.BoundaryTag
  cells := route.mesh.cells
  orderedFaces := route.mesh.orderedFaces
  nodePosition := route.mesh.nodePosition
  cellNodes := route.mesh.cellNodes
  faceEdges := route.mesh.faceEdges
  measure := fun c => volumes[(route.indices.slot c).val]?.getD 0
  area := fun f => areas[route.faceSlot f]?.getD (0, 0)
  incidentCell := route.mesh.incidentCell
  incidences := route.mesh.incidences
  owner := route.mesh.owner
  neighbor := route.mesh.neighbor

private def exactIndices {S : Type} (route : Route S) (volumes : Array ℚ)
    (areas : Array (Area ℚ)) : CellIndex (exactMesh route volumes areas) :=
  ⟨route.indices.slot, route.indices.cell_at_slot, route.indices.slot_of_cell⟩

abbrev RefState := CartesianEuler.State ℚ

structure VerifiedReferenceFace where
  data : FaceData
  evidence : FaceEvidence
  checked : (checkReferenceFace data).result = .ok evidence

structure ReferenceStage where
  input : Array RefState
  output : Thunk (Array RefState)
  faces : Array VerifiedReferenceFace
  localCfl : Array ℚ
  cflChecked : localCfl.all (· ≤ 1/2) = true

private def refModel (g : ℚ) : Model ℚ (Area ℚ) RefState :=
  CartesianEuler.model g abs (fun _ => 0) max (fun _ => true)

private def referenceAreas {S : Type} (faces : Array (StageFace S)) : Array (Area ℚ) :=
  faces.map fun f =>
    let length := (E1.value f.length).getD 0
    (length * f.data.normal.1, length * f.data.normal.2)

private def referenceCfl {S : Type} (route : Route S) (dt : ℚ) (volumes : Array ℚ)
    (native : NativeStage S) : Array ℚ :=
  let exact := exactMesh route volumes (referenceAreas native.prepared.faces)
  let index := exactIndices route volumes (referenceAreas native.prepared.faces)
  let coefficient (face : exact.Face) : ℚ :=
    (native.prepared.faces[route.faceSlot face]?.bind (fun f => E1.value f.selection.coefficient)).getD 0
  (cellRates (m := exact) index 2 coefficient).toArray.map (fun q => dt * q)

private def referenceData {S : Type} (face : StageFace S) (input : Array RefState) : Option FaceData := do
  let l ← input[face.owner]?
  let r ← input[face.neighbor]?
  return {face.data with left := l.get, right := r.get, speed := face.selection.effectiveSpeed}

def faceSignature (data : FaceData) : List ℚ :=
  [data.gamma, data.normal.1, data.normal.2, data.speed] ++
    (List.finRange 4).map data.left ++ (List.finRange 4).map data.right

def stageBinding {S : Type} (route : Route S) (dt : ℚ) (volumes : Array ℚ)
    (native : NativeStage S) (reference : ReferenceStage) : Prop :=
  native.prepared.faces.size = route.mesh.orderedFaces.size ∧
  reference.faces.size = native.prepared.faces.size ∧
  (native.prepared.faces.mapM fun f => (referenceData f reference.input).map faceSignature) =
      some (reference.faces.map (faceSignature ∘ VerifiedReferenceFace.data)) ∧
  reference.localCfl = referenceCfl route dt volumes native

private instance {S : Type} (route : Route S) (dt : ℚ) (volumes : Array ℚ)
    (native : NativeStage S) (reference : ReferenceStage) : Decidable (stageBinding route dt volumes native reference) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

structure ReferenceBinding {S : Type} (route : Route S) (method : Method)
    (dt : ℚ) (volumes : Array ℚ) (initial : Array RefState)
    (stages : Array (NativeStage S)) (ledger : Array ReferenceStage) : Prop where
  stepCount : ledger.size = stages.size
  tableauCount : ledger.size = (if method = .fe then 1 else 3)
  initialWords : ledger[0]?.map (·.input) = some initial
  coupled : (Array.zip stages ledger).all (fun (n, r) => decide (stageBinding route dt volumes n r)) = true

private def referenceForward {S : Type} (route : Route S) (g dt : ℚ) (volumes : Array ℚ)
    (native : NativeStage S) (input : Array RefState) : Except String ReferenceStage := do
  let records := native.prepared.faces
  let geom := referenceAreas records
  let exact := exactMesh route volumes geom
  let index := exactIndices route volumes geom
  let cfl := referenceCfl route dt volumes native
  if hCfl : cfl.all (· ≤ 1/2) = true then
    let model := refModel g
    let field (c : exact.Cell) := input[(index.slot c).val]?.getD model.zero
    let evaluated ← records.mapM fun f => do
      let some data := referenceData f input | throw "face-orientation-mismatch"
      match h : (checkReferenceFace data).result with
      | .error reason => throw (faceReason reason)
      | .ok proof => return (⟨data, proof, h⟩ : VerifiedReferenceFace)
    let output := Thunk.mk fun _ =>
      let flux (f : exact.Face) :=
        match records[route.faceSlot f]?, evaluated[route.faceSlot f]? with
        | some original, some verified =>
          let alpha := (E1.value original.selection.coefficient).getD 0
          let faceModel := { model with speed := fun _ _ _ => alpha }
          rusanov faceModel (1 / 2) (exact.area f)
            (CartesianEuler.pack verified.data.left) (CartesianEuler.pack verified.data.right)
        | _, _ => model.zero
      -- Share the ordered scatter across cell reads.
      let sums := scatterSlots model index flux
      let operation := fvOperator (m := exact) model 1 (fun _ _ c => sums[index.slot c])
      exact.cells.map (advanceFV model operation 0 dt field)
    return ⟨input, output, evaluated, cfl, hCfl⟩
  else throw "stage-cfl-mismatch"

def decodeReferenceInput {S : Type} (route : Route S) (input : Array S) : Except String (Array RefState) :=
  input.mapM fun x =>
    ((decodeState (route.asEuler x)).map CartesianEuler.pack).mapError fun _ => "nonfinite-word"

private abbrev DecodedReference {S : Type} (route : Route S) (method : Method)
    (word : Float) (input : Array S) (stages : Array (NativeStage S)) :=
  { ledger : Array ReferenceStage // ∃ (dt : ℚ) (volumes : Array ℚ) (initial : Array RefState),
    decoded word = .ok dt ∧ route.mesh.cells.mapM (fun c => decoded (route.mesh.measure c)) = .ok volumes ∧
    decodeReferenceInput route input = .ok initial ∧
    ReferenceBinding route method dt volumes initial stages ledger }

private def certifyReferenceStep {S : Type} (route : Route S) (method : Method) (dt : Float)
    (input : Array S) (stages : Array (NativeStage S)) : Except String (DecodedReference route method dt input stages) := do
  let g ← decoded route.gamma
  let time ← decoded dt
  let values ← decodeReferenceInput route input
  let volumes ← route.mesh.cells.mapM fun c => decoded (route.mesh.measure c)
  let model := refModel g
  let (_, ledger) ← (runTableau (M := StateT (Array ReferenceStage) (Except String))
    (method.tableau (α := ℚ)) (T := Unit) (X := Thunk (Array RefState)) (fun _ _ _ => ())
    (fun _ _ _ state => do
      let done ← get
      let some native := stages[done.size]? | throw "stage-coverage-mismatch"
      let calculated ← liftM (referenceForward route g time volumes native state.get)
      set (done.push calculated)
      return calculated.output)
    (fun _ a l b r => pure (Thunk.mk fun _ =>
      Array.zipWith (fun x y => model.add (model.scale a x) (model.scale b y)) l.get r.get))
    () () (Thunk.mk fun _ => values)).run #[]
  if count : ledger.size = stages.size then
    if tableau : ledger.size = (if method = .fe then 1 else 3) then
      if initialWords : ledger[0]?.map (·.input) = some values then
        if coupled : (Array.zip stages ledger).all (fun (n, r) => decide (stageBinding route time volumes n r)) then
          if decodedWords : decoded dt = .ok time ∧
              route.mesh.cells.mapM (fun c => decoded (route.mesh.measure c)) = .ok volumes ∧
              decodeReferenceInput route input = .ok values then
            return ⟨ledger, time, volumes, values,
              decodedWords.1, decodedWords.2.1, decodedWords.2.2, ⟨count, tableau, initialWords, coupled⟩⟩
          else throw "reference-word-mismatch"
        else throw "reference-face-binding-mismatch"
      else throw "reference-initial-state-mismatch"
    else throw "stage-coverage-mismatch"
  else throw "stage-coverage-mismatch"

def replayReferenceStep {S : Type} (route : Route S) (method : Method) (dt : Float)
    (input : Array S) (stages : Array (NativeStage S)) : Except String (Array ReferenceStage) :=
  (certifyReferenceStep route method dt input stages).map Subtype.val

theorem verifyRun_sound {S : Type} {route : Route S} {method : Method} {dt : Float}
    {input : Array S} {stages : Array (NativeStage S)} {ledger : Array ReferenceStage}
    (success : replayReferenceStep route method dt input stages = .ok ledger) :
    (∃ (time : ℚ) (volumes : Array ℚ) (decodedInput : Array RefState),
      decoded dt = .ok time ∧ route.mesh.cells.mapM (fun c => decoded (route.mesh.measure c)) = .ok volumes ∧
      decodeReferenceInput route input = .ok decodedInput ∧
      ReferenceBinding route method time volumes decodedInput stages ledger) ∧
    ∀ stage ∈ ledger, (∀ c ∈ stage.localCfl, c ≤ 1/2) ∧
      ∀ face ∈ stage.faces, let data := face.data
        RusanovFaceEntropy (Blocks.euler2DDomain data.gamma) (physicalEulerEntropy data.gamma)
          (Mesh2D.Euler.physical data.gamma (castArea data.normal))
          (eulerEntropyFlux data.gamma (castArea data.normal)) data.speed
          (castState data.left) (castState data.right) ∧
        face.evidence.bounds.Encloses data.gamma (castArea data.normal) data.speed
          (castState data.left) (castState data.right) := by
  constructor
  · cases h : certifyReferenceStep route method dt input stages with
    | error e => simp [replayReferenceStep, h, Except.map] at success
    | ok replay =>
      have identity : replay.val = ledger := by simpa [replayReferenceStep, h, Except.map] using success
      exact identity ▸ replay.property
  · intro stage _
    refine ⟨?_, fun face _ => checkReferenceFace_sound face.data face.checked⟩
    intro c hc
    exact of_decide_eq_true ((Array.all_eq_true_iff_forall_mem.mp stage.cflChecked) c hc)

/-- Pair the mathematical incident faces with the ordered reference certificate,
using the negative normal at the neighbor. -/
def bindsCellFace {I : Type} (faces : EulerCellFaces I 4) (g : ℝ)
    (u : RealState) (incidence : I) (f : VerifiedReferenceFace) : Prop :=
  let d := f.data
  let physical := Mesh2D.Euler.physical g (castArea d.normal)
  let entropyFlux := eulerEntropyFlux g (castArea d.normal)
  (d.gamma : ℝ) = g ∧ (d.speed : ℝ) = faces.rate incidence ∧
    ((u = castState d.left ∧ faces.neighbor incidence = castState d.right ∧
      faces.physical incidence = physical ∧ faces.normalFlux incidence = entropyFlux) ∨
     (u = castState d.right ∧ faces.neighbor incidence = castState d.left ∧
      faces.physical incidence = (fun q => -physical q) ∧ faces.normalFlux incidence = (fun q => -entropyFlux q)))

theorem replayReferenceCellFE_entropy {S I : Type} [Fintype I] {route : Route S} {method : Method}
    {dt : Float} {input : Array S} {stages : Array (NativeStage S)} {ledger : Array ReferenceStage}
    (success : replayReferenceStep route method dt input stages = .ok ledger)
    (s : ReferenceStage) (tracked : s ∈ ledger) {g factor : ℝ} (gamma : 1 < g) {u : RealState}
    (faces : EulerCellFaces I 4) (initial : u ∈ Blocks.euler2DDomain g)
    (time : 0 ≤ factor) (lengths : ∀ i, 0 ≤ faces.length i) (speeds : ∀ i, 0 < faces.rate i)
    {cfl : ℚ} (recorded : cfl ∈ s.localCfl)
    (cellRate : ∑ i, faces.weight factor i = 2 * (cfl : ℝ))
    (closure : ∑ i, faces.length i • faces.physical i u = 0)
    (entropyClosure : ∑ i, faces.length i * faces.normalFlux i u = 0)
    (paired : ∀ i, ∃ f ∈ s.faces, bindsCellFace faces g u i f) :
    faces.advance factor u ∈ Blocks.euler2DDomain g ∧ physicalEulerEntropy g (faces.advance factor u) ≤
      physicalEulerEntropy g u - factor * ∑ i, faces.length i *
        rusanovEntropyFlux (physicalEulerEntropy g) (faces.normalFlux i) (faces.rate i) u (faces.neighbor i) := by
  have certified := (verifyRun_sound success).2 s tracked
  have cap : (cfl : ℝ) ≤ 1/2 := by
    have casted := (Rat.cast_le (K := ℝ)).mpr (certified.1 cfl recorded)
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using casted
  apply selectedEulerFE_entropy faces gamma initial time lengths speeds (by rw [cellRate]; linarith)
    closure entropyClosure
  intro i
  obtain ⟨f, member, gh, speed, sides⟩ := paired i
  have condition := (certified.2 f member).1
  rw [gh] at condition
  rcases sides with ⟨left, right, physical, entropyFlux⟩ | ⟨left, right, physical, entropyFlux⟩
  · rw [left, right, physical, entropyFlux, ← speed]
    exact condition
  · rw [left, right, physical, entropyFlux, ← speed]
    exact rusanovFaceEntropy_reverse condition

structure ReferenceCellUpdate (I : Type) [Fintype I] (ledger : Array ReferenceStage) (slot : Nat)
    (g : ℝ) (u v : RealState) (loss : ℝ) where
  stage : ReferenceStage
  atSlot : ledger[slot]? = some stage
  faces : EulerCellFaces I 4
  factor : ℝ
  time : 0 ≤ factor
  lengths : ∀ i, 0 ≤ faces.length i
  speeds : ∀ i, 0 < faces.rate i
  cfl : ℚ
  cflRecorded : cfl ∈ stage.localCfl
  cellRate : ∑ i, faces.weight factor i = 2 * (cfl : ℝ)
  closure : ∑ i, faces.length i • faces.physical i u = 0
  entropyClosure : ∑ i, faces.length i * faces.normalFlux i u = 0
  paired : ∀ i, ∃ f ∈ stage.faces, bindsCellFace faces g u i f
  output : faces.advance factor u = v
  balance : factor * (∑ i, faces.length i *
    rusanovEntropyFlux (physicalEulerEntropy g) (faces.normalFlux i) (faces.rate i) u (faces.neighbor i)) = loss

private theorem ReferenceCellUpdate.sound {S I : Type} [Fintype I] {route : Route S} {method : Method}
    {dt : Float} {input : Array S} {stages : Array (NativeStage S)} {ledger : Array ReferenceStage}
    (success : replayReferenceStep route method dt input stages = .ok ledger)
    {slot : Nat} {g : ℝ} (gamma : 1 < g) {u v : RealState} {loss : ℝ}
    (initial : u ∈ Blocks.euler2DDomain g) (update : ReferenceCellUpdate I ledger slot g u v loss) :
    v ∈ Blocks.euler2DDomain g ∧ physicalEulerEntropy g v ≤ physicalEulerEntropy g u - loss := by
  have tracked := Array.mem_iff_getElem?.2 ⟨slot, update.atSlot⟩
  have result := replayReferenceCellFE_entropy success update.stage tracked gamma update.faces initial
    update.time update.lengths update.speeds update.cflRecorded update.cellRate update.closure
    update.entropyClosure update.paired
  rwa [update.output, update.balance] at result

theorem replayReferenceCellSSP_entropy {S I : Type} [Fintype I] {route : Route S} {dt : Float}
    {input : Array S} {stages : Array (NativeStage S)} {ledger : Array ReferenceStage}
    (success : replayReferenceStep route .ssprk3 dt input stages = .ok ledger)
    {g : ℝ} (gamma : 1 < g) {u u₁ u₂ u₄ : RealState} (initial : u ∈ Blocks.euler2DDomain g)
    {loss₀ loss₁ loss₃ : ℝ}
    (first : ReferenceCellUpdate I ledger 0 g u u₁ loss₀)
    (second : ReferenceCellUpdate I ledger 1 g u₁ u₂ loss₁)
    (third : ReferenceCellUpdate I ledger 2 g ((3/4 : ℝ) • u + (1/4 : ℝ) • u₂) u₄ loss₃) :
    let out := (1/3 : ℝ) • u + (2/3 : ℝ) • u₄
    out ∈ Blocks.euler2DDomain g ∧ physicalEulerEntropy g out ≤
      physicalEulerEntropy g u - (loss₀ + loss₁)/6 - (2/3) * loss₃ := by
  have h₀ := first.sound success gamma initial
  have h₁ := second.sound success gamma h₀.1
  have blend := (physicalEulerEntropy_convex gamma).1 initial h₁.1
    (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)
  have h₂ := third.sound success gamma blend
  exact selectedEulerSSP_entropy gamma initial h₁.1 h₂.1 h₀.2 h₁.2 h₂.2

end CFDLean.Exec.FV.Contracts.EulerFace
