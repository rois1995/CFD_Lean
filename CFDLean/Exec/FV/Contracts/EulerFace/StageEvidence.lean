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
    (dt : Float) (input : Array S) (first : Option (PreparedStage S) := none) :
    Except String (Array S × Array (NativeStage S)) :=
  (runTableau (M := StateT (Array (NativeStage S)) (Except String)) (method.tableau (α := Float))
    (T := Unit) (fun _ _ _ => ()) (fun _ _ _ states => do
      let seen ← get
      let cache := if seen.isEmpty then first else none
      let prepared ← liftM <| match cache with
        | some stored => pure stored
        | none => prepareStage route policy states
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
  checked : (checkNativeFace data).result = .ok evidence

structure ReferenceStage where
  input : Array RefState
  output : Thunk (Array RefState)
  faces : Array VerifiedReferenceFace
  localCfl : Array ℚ
  cflChecked : localCfl.all (· ≤ 1/2) = true

private def refModel (g : ℚ) : Model ℚ (Area ℚ) RefState :=
  CartesianEuler.model g abs (fun _ => 0) max (fun _ => true)

private def referenceForward {S : Type} (route : Route S) (g dt : ℚ) (volumes : Array ℚ)
    (native : NativeStage S) (input : Array RefState) : Except String ReferenceStage := do
  let records := native.prepared.faces
  let geom := records.map fun f =>
    let length := (E1.value f.length).getD 0
    (length * f.data.normal.1, length * f.data.normal.2)
  let exact := exactMesh route volumes geom
  let index := exactIndices route volumes geom
  let coefficient (face : exact.Face) : ℚ :=
    (records[route.faceSlot face]?.bind (fun f => E1.value f.selection.coefficient)).getD 0
  let cfl := (cellRates (m := exact) index 2 coefficient).toArray.map (fun q => dt * q)
  if hCfl : cfl.all (· ≤ 1/2) = true then
    let model := refModel g
    let field (c : exact.Cell) := input[(index.slot c).val]?.getD model.zero
    let evaluated ← records.mapM fun f => do
      let some l := input[f.owner]? | throw "face-orientation-mismatch"
      let some r := input[f.neighbor]? | throw "face-orientation-mismatch"
      let data := {f.data with left := l.get, right := r.get, speed := f.selection.effectiveSpeed}
      match h : (checkNativeFace data).result with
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
      let residual := scatter model index flux
      let operation := fvOperator (m := exact) model 1 (fun _ _ => residual)
      exact.cells.map (advanceFV model operation 0 dt field)
    return ⟨input, output, evaluated, cfl, hCfl⟩
  else throw "stage-cfl-mismatch"

def replayReferenceStep {S : Type} (route : Route S) (method : Method) (dt : Float)
    (input : Array S) (stages : Array (NativeStage S)) : Except String (Array ReferenceStage) := do
  let g ← decoded route.gamma
  let time ← decoded dt
  let values ← input.mapM fun x =>
    ((decodeState (route.asEuler x)).map CartesianEuler.pack).mapError fun _ => "nonfinite-word"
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
  unless ledger.size == stages.size do throw "stage-coverage-mismatch"
  return ledger

theorem verifyRun_sound {S : Type} {route : Route S} {method : Method} {dt : Float}
    {input : Array S} {stages : Array (NativeStage S)} {ledger : Array ReferenceStage}
    (_success : replayReferenceStep route method dt input stages = .ok ledger) :
    ∀ stage ∈ ledger, (∀ c ∈ stage.localCfl, c ≤ 1/2) ∧
      ∀ face ∈ stage.faces, let data := face.data
        RusanovFaceEntropy (Blocks.euler2DDomain data.gamma) (physicalEulerEntropy data.gamma)
          (Mesh2D.Euler.physical data.gamma (castArea data.normal))
          (eulerEntropyFlux data.gamma (castArea data.normal)) data.speed
          (castState data.left) (castState data.right) ∧
        face.evidence.bounds.Encloses data.gamma (castArea data.normal) data.speed
          (castState data.left) (castState data.right) := by
  intro stage _
  refine ⟨?_, fun face _ => checkNativeFace_sound face.data face.checked⟩
  intro c hc
  exact of_decide_eq_true ((Array.all_eq_true_iff_forall_mem.mp stage.cflChecked) c hc)

end CFDLean.Exec.FV.Contracts.EulerFace
