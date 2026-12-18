import CFDLean.Exec.E1.ExactStep
import CFDLean.Exec.FV.Contracts.EulerFace.Prepared
import CFDLean.Exec.FV.Contracts.EulerFace.CellReplay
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

def replayCell (values : Array RefState) (slot : Nat) : Mesh2D.Euler.State ℚ :=
  (values[slot]?.getD (CartesianEuler.pack 0)).get

structure ReferenceStage where
  input : Array RefState
  output : Array RefState
  faces : Array VerifiedReferenceFace
  localCfl : Array ℚ
  cflChecked : localCfl.all (· ≤ 1/2) = true
  gamma : ℚ
  dt : ℚ
  volumes : Array ℚ
  incidences : Array (Array CellIncidence)
  outputSize : output.size = input.size
  cellsChecked : ∀ i : Fin input.size,
    cellCheck gamma (dt / volumes[i.val]?.getD 0) (localCfl[i.val]?.getD 0)
      (incidences[i.val]?.getD #[]) (replayCell input i) (replayCell output i)

noncomputable def ReferenceStage.loss (s : ReferenceStage) (slot : Nat) : ℝ :=
  incidenceLoss s.gamma (s.dt / s.volumes[slot]?.getD 0) (s.incidences[slot]?.getD #[])
    (replayCell s.input slot)

theorem ReferenceStage.cell_sound (s : ReferenceStage) (slot : Nat) (inRange : slot < s.input.size)
    (initial : castState (replayCell s.input slot) ∈ Blocks.euler2DDomain (s.gamma : ℝ)) :
    castState (replayCell s.output slot) ∈ Blocks.euler2DDomain (s.gamma : ℝ) ∧
    physicalEulerEntropy s.gamma (castState (replayCell s.output slot)) ≤
      physicalEulerEntropy s.gamma (castState (replayCell s.input slot)) - s.loss slot :=
  cellCheck_sound (s.cellsChecked ⟨slot, inRange⟩) initial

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

private def referenceIncidences {S : Type} (cells : Nat) (records : Array (StageFace S))
    (evaluated : Array VerifiedReferenceFace) : Array (Array CellIncidence) :=
  (records.zip evaluated).foldl (fun buckets (entry, face) =>
    let length := (E1.value entry.length).getD 0
    let buckets := buckets.modify entry.owner (·.push ⟨face, length, false⟩)
    buckets.modify entry.neighbor (·.push ⟨face, length, true⟩)) (Array.replicate cells #[])

private def incidenceSignatures (cells : Array (Array CellIncidence)) :=
  cells.map (·.map fun f => (f.length, f.reversed, faceSignature f.face.data))

def faceRateBinding {S : Type} (f : StageFace S) : Prop :=
  match E1.value f.length, E1.value f.selection.coefficient with
  | some length, some coefficient => 0 < length ∧ f.selection.effectiveSpeed = coefficient / length
  | _, _ => False

instance {S : Type} (f : StageFace S) : Decidable (faceRateBinding f) := by
  unfold faceRateBinding
  split <;> infer_instance

def stageBinding {S : Type} (route : Route S) (g dt : ℚ) (volumes : Array ℚ)
    (native : NativeStage S) (reference : ReferenceStage) : Prop :=
  native.prepared.faces.size = route.mesh.orderedFaces.size ∧
  reference.faces.size = native.prepared.faces.size ∧
  (native.prepared.faces.mapM fun f => (referenceData f reference.input).map faceSignature) =
      some (reference.faces.map (faceSignature ∘ VerifiedReferenceFace.data)) ∧
  reference.localCfl = referenceCfl route dt volumes native ∧
  reference.gamma = g ∧ reference.dt = dt ∧ reference.volumes = volumes ∧
  native.prepared.faces.all (fun f => decide (faceRateBinding f)) = true ∧
  incidenceSignatures reference.incidences = incidenceSignatures
    (referenceIncidences reference.input.size native.prepared.faces reference.faces)

private instance {S : Type} (route : Route S) (g dt : ℚ) (volumes : Array ℚ)
    (native : NativeStage S) (reference : ReferenceStage) :
    Decidable (stageBinding route g dt volumes native reference) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def referenceBlend (a b : ℚ) (left right : Array RefState) : Array RefState :=
  left.zipWith (fun x y => CartesianEuler.pack (fun k => a * x.get k + b * y.get k)) right

private theorem referenceBlend_size (a b : ℚ) (left right : Array RefState) :
    (referenceBlend a b left right).size = min left.size right.size := by
  simp [referenceBlend]

private theorem referenceBlend_cell (a b : ℚ) {left right : Array RefState} {slot : Nat}
    (l : slot < left.size) (r : slot < right.size) :
    castState (replayCell (referenceBlend a b left right) slot) =
      (a : ℝ) • castState (replayCell left slot) + (b : ℝ) • castState (replayCell right slot) := by
  have within : slot < (referenceBlend a b left right).size := by
    rw [referenceBlend_size]
    exact lt_min l r
  funext k
  simp only [replayCell, castState, Array.getElem?_eq_getElem within, Array.getElem?_eq_getElem l,
    Array.getElem?_eq_getElem r, Option.getD_some, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  simp [referenceBlend, CartesianEuler.unpack_pack, Array.getElem_zipWith]

def referenceComposition (g : ℚ) (method : Method) (initial final : Array RefState)
    (ledger : Array ReferenceStage) : Prop :=
  match method with
  | .fe => match ledger[0]? with
    | some stage => stage.gamma = g ∧ stage.input = initial ∧ stage.output = final
    | none => False
  | .ssprk3 => match ledger[0]?, ledger[1]?, ledger[2]? with
    | some first, some second, some third =>
      first.gamma = g ∧ second.gamma = g ∧ third.gamma = g ∧
      first.input = initial ∧ second.input = first.output ∧
      third.input = referenceBlend (3/4) (1/4) initial second.output ∧
      final = referenceBlend (1/3) (2/3) initial third.output
    | _, _, _ => False

instance (g : ℚ) (method : Method) (initial final : Array RefState) (ledger : Array ReferenceStage) :
    Decidable (referenceComposition g method initial final ledger) := by
  unfold referenceComposition
  split <;> split <;> infer_instance

def referenceInitialAdmissible (g : ℚ) (initial : Array RefState) : Prop :=
  ∀ i : Fin initial.size, let u := replayCell initial i
    0 < u 0 ∧ 0 < Mesh2D.Euler.pressure g u

instance (g : ℚ) (initial : Array RefState) : Decidable (referenceInitialAdmissible g initial) :=
  inferInstanceAs (Decidable (∀ _ : Fin initial.size, _ ∧ _))

private theorem referenceInitialAdmissible_sound {g : ℚ} {initial : Array RefState}
    (checked : referenceInitialAdmissible g initial) (slot : Nat) (within : slot < initial.size) :
    castState (replayCell initial slot) ∈ Blocks.euler2DDomain (g : ℝ) := by
  obtain ⟨rho, pressure⟩ := checked ⟨slot, within⟩
  constructor
  · change 0 < (replayCell initial slot 0 : ℝ)
    exact_mod_cast rho
  · simpa [Mesh2D.Euler.pressure, castState] using (Rat.cast_pos (K := ℝ)).2 pressure

/-- The loss is the outward entropy transfer from the actual checked incidences. -/
noncomputable def referenceEntropyBound (g : ℚ) (method : Method) (initial final : Array RefState)
    (ledger : Array ReferenceStage) : Prop :=
  match method with
  | .fe => match ledger[0]? with
    | some stage => ∀ slot < initial.size, let u := castState (replayCell initial slot)
      let out := castState (replayCell final slot)
      out ∈ Blocks.euler2DDomain (g : ℝ) ∧
        physicalEulerEntropy g out ≤ physicalEulerEntropy g u - stage.loss slot
    | none => False
  | .ssprk3 => match ledger[0]?, ledger[1]?, ledger[2]? with
    | some first, some second, some third => ∀ slot < initial.size,
      let u := castState (replayCell initial slot)
      let out := castState (replayCell final slot)
      out ∈ Blocks.euler2DDomain (g : ℝ) ∧
        physicalEulerEntropy g out ≤ physicalEulerEntropy g u -
          (first.loss slot + second.loss slot)/6 - (2/3) * third.loss slot
    | _, _, _ => False

theorem replayReferenceCellFE_entropy {g : ℚ} {initial final : Array RefState}
    {ledger : Array ReferenceStage} (admissible : referenceInitialAdmissible g initial)
    (checked : referenceComposition g .fe initial final ledger) :
    referenceEntropyBound g .fe initial final ledger := by
  cases index : ledger[0]? with
  | none => simp [referenceComposition, index] at checked
  | some stage =>
    obtain ⟨hg, hi, ho⟩ := (show stage.gamma = g ∧ stage.input = initial ∧ stage.output = final by
      simpa [referenceComposition, index] using checked)
    subst initial
    subst final
    subst g
    simp only [referenceEntropyBound, index]
    intro slot within
    exact stage.cell_sound slot within (referenceInitialAdmissible_sound admissible slot within)

theorem replayReferenceCellSSP_entropy {g : ℚ} (hg : 1 < (g : ℝ)) {initial final : Array RefState}
    {ledger : Array ReferenceStage} (admissible : referenceInitialAdmissible g initial)
    (checked : referenceComposition g .ssprk3 initial final ledger) :
    referenceEntropyBound g .ssprk3 initial final ledger := by
  cases h₀ : ledger[0]? <;> cases h₁ : ledger[1]? <;> cases h₂ : ledger[2]? <;>
    simp only [referenceComposition, h₀, h₁, h₂] at checked
  case some.some.some s₀ s₁ s₂ =>
    obtain ⟨g₀, g₁, g₂, u₀, u₁, u₂, out⟩ := checked
    simp only [referenceEntropyBound, h₀, h₁, h₂]
    intro slot within
    have initialOk := referenceInitialAdmissible_sound admissible slot within
    have size₀ : slot < s₀.input.size := u₀.symm ▸ within
    have size₁ : slot < s₁.input.size := by rw [u₁, s₀.outputSize]; exact size₀
    have sizeSecond : slot < s₁.output.size := by rw [s₁.outputSize]; exact size₁
    have size₂ : slot < s₂.input.size := by
      rw [u₂, referenceBlend_size]
      exact lt_min within sizeSecond
    have sizeThird : slot < s₂.output.size := by rw [s₂.outputSize]; exact size₂
    have first := s₀.cell_sound slot size₀
    rw [g₀, u₀] at first
    have firstOk := first initialOk
    have second := s₁.cell_sound slot size₁
    rw [g₁, u₁] at second
    have secondOk := second firstOk.1
    have third := s₂.cell_sound slot size₂
    rw [g₂, u₂, referenceBlend_cell _ _ within sizeSecond] at third
    have combined := (physicalEulerEntropy_convex hg).1 initialOk secondOk.1
      (by norm_num : (0 : ℝ) ≤ (↑(3/4 : ℚ) : ℝ)) (by norm_num : (0 : ℝ) ≤ (↑(1/4 : ℚ) : ℝ))
      (by norm_num)
    have thirdOk := third combined
    have result := selectedEulerSSP_entropy hg initialOk secondOk.1 thirdOk.1 firstOk.2 secondOk.2
      (by simpa using thirdOk.2)
    dsimp only at result
    rw [out, referenceBlend_cell _ _ within sizeThird]
    simpa using result

structure ReferenceBinding {S : Type} (route : Route S) (method : Method)
    (g dt : ℚ) (volumes : Array ℚ) (initial : Array RefState)
    (stages : Array (NativeStage S)) (ledger : Array ReferenceStage) (final : Array RefState) : Prop where
  stepCount : ledger.size = stages.size
  tableauCount : ledger.size = (if method = .fe then 1 else 3)
  initialWords : ledger[0]?.map (·.input) = some initial
  coupled : (Array.zip stages ledger).all (fun (n, r) => decide (stageBinding route g dt volumes n r)) = true
  composition : referenceComposition g method initial final ledger
  gammaAdmissible : 1 < g
  initialAdmissible : referenceInitialAdmissible g initial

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
    let output := Id.run do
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
      return exact.cells.map (advanceFV model operation 0 dt field)
    let incidences := referenceIncidences input.size records evaluated
    if size : output.size = input.size then
      if checks : ∀ i : Fin input.size,
          cellCheck g (dt / volumes[i.val]?.getD 0) (cfl[i.val]?.getD 0) (incidences[i.val]?.getD #[])
            (replayCell input i) (replayCell output i) then
        return ⟨input, output, evaluated, cfl, hCfl, g, dt, volumes, incidences, size, checks⟩
      else throw "reference-cell-balance-mismatch"
    else throw "stage-coverage-mismatch"
  else throw "stage-cfl-mismatch"

def decodeReferenceInput {S : Type} (route : Route S) (input : Array S) : Except String (Array RefState) :=
  input.mapM fun x =>
    ((decodeState (route.asEuler x)).map CartesianEuler.pack).mapError fun _ => "nonfinite-word"

structure ReferenceResult where
  ledger : Array ReferenceStage
  output : Array RefState

private abbrev DecodedReference {S : Type} (route : Route S) (method : Method)
    (word : Float) (input : Array S) (stages : Array (NativeStage S)) :=
  { result : ReferenceResult // ∃ (g dt : ℚ) (volumes : Array ℚ) (initial : Array RefState),
    decoded route.gamma = .ok g ∧ decoded word = .ok dt ∧
    route.mesh.cells.mapM (fun c => decoded (route.mesh.measure c)) = .ok volumes ∧
    decodeReferenceInput route input = .ok initial ∧
    ReferenceBinding route method g dt volumes initial stages result.ledger result.output }

private def certifyReferenceStep {S : Type} (route : Route S) (method : Method) (dt : Float)
    (input : Array S) (stages : Array (NativeStage S)) : Except String (DecodedReference route method dt input stages) := do
  let g ← decoded route.gamma
  let time ← decoded dt
  let values ← decodeReferenceInput route input
  let volumes ← route.mesh.cells.mapM fun c => decoded (route.mesh.measure c)
  let (final, ledger) ← (runTableau (M := StateT (Array ReferenceStage) (Except String))
    (method.tableau (α := ℚ)) (T := Unit) (X := Thunk (Array RefState)) (fun _ _ _ => ())
    (fun _ _ _ state => do
      let done ← get
      let some native := stages[done.size]? | throw "stage-coverage-mismatch"
      let calculated ← liftM (referenceForward route g time volumes native state.get)
      set (done.push calculated)
      return (Thunk.mk fun _ => calculated.output))
    (fun _ a l b r => pure (Thunk.mk fun _ =>
      referenceBlend a b l.get r.get))
    () () (Thunk.mk fun _ => values)).run #[]
  if count : ledger.size = stages.size then
    if tableau : ledger.size = (if method = .fe then 1 else 3) then
      if initialWords : ledger[0]?.map (·.input) = some values then
        if coupled : (Array.zip stages ledger).all (fun (n, r) => decide (stageBinding route g time volumes n r)) then
          if decodedWords : decoded route.gamma = .ok g ∧ decoded dt = .ok time ∧
              route.mesh.cells.mapM (fun c => decoded (route.mesh.measure c)) = .ok volumes ∧
              decodeReferenceInput route input = .ok values then
            if order : referenceComposition g method values final.get ledger then
              if eligible : 1 < g ∧ referenceInitialAdmissible g values then
                return ⟨⟨ledger, final.get⟩, g, time, volumes, values,
                  decodedWords.1, decodedWords.2.1, decodedWords.2.2.1, decodedWords.2.2.2,
                  ⟨count, tableau, initialWords, coupled, order, eligible.1, eligible.2⟩⟩
              else throw "inadmissible-endpoint"
            else throw "reference-tableau-mismatch"
          else throw "reference-word-mismatch"
        else throw "reference-face-binding-mismatch"
      else throw "reference-initial-state-mismatch"
    else throw "stage-coverage-mismatch"
  else throw "stage-coverage-mismatch"

def replayReferenceStep {S : Type} (route : Route S) (method : Method) (dt : Float)
    (input : Array S) (stages : Array (NativeStage S)) : Except String ReferenceResult :=
  (certifyReferenceStep route method dt input stages).map Subtype.val

private theorem verifyReference_sound {S : Type} {route : Route S} {method : Method} {dt : Float}
    {input : Array S} {stages : Array (NativeStage S)} {result : ReferenceResult}
    (success : replayReferenceStep route method dt input stages = .ok result) :
    (∃ (g time : ℚ) (volumes : Array ℚ) (decodedInput : Array RefState),
      decoded route.gamma = .ok g ∧ decoded dt = .ok time ∧ route.mesh.cells.mapM (fun c => decoded (route.mesh.measure c)) = .ok volumes ∧
      decodeReferenceInput route input = .ok decodedInput ∧
      ReferenceBinding route method g time volumes decodedInput stages result.ledger result.output) ∧
    ∀ stage ∈ result.ledger, (∀ c ∈ stage.localCfl, c ≤ 1/2) ∧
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
      have identity : replay.val = result := by simpa [replayReferenceStep, h, Except.map] using success
      exact identity ▸ replay.property
  · intro stage _
    refine ⟨?_, fun face _ => checkReferenceFace_sound face.data face.checked⟩
    intro c hc
    exact of_decide_eq_true ((Array.all_eq_true_iff_forall_mem.mp stage.cflChecked) c hc)

structure CheckedStep (S : Type) where
  first : PreparedStage S
  dt : Float
  output : Array S
  stages : Array (NativeStage S)
  reference : ReferenceResult

private def checkedStepBinding {S : Type} (route : Route S) (policy : SpeedPolicy) (method : Method)
    (chooseDt : PreparedStage S → Float) (input : Array S)
    (hints : Option (Array (Array (Array ProbeHint)))) (step : CheckedStep S) : Prop :=
  prepareStage route policy input (hints.bind (·[0]?)) = .ok step.first ∧
  step.dt = chooseDt step.first ∧
  replayNativeStep route policy method step.dt input (some step.first) hints = .ok (step.output, step.stages) ∧
  replayReferenceStep route method step.dt input step.stages = .ok step.reference

private def certifyCheckedStep {S : Type} (route : Route S) (policy : SpeedPolicy) (method : Method)
    (chooseDt : PreparedStage S → Float) (input : Array S)
    (hints : Option (Array (Array (Array ProbeHint)))) :
    Except String { step : CheckedStep S // checkedStepBinding route policy method chooseDt input hints step } :=
  match hfirst : prepareStage route policy input (hints.bind (·[0]?)) with
  | .error reason => .error reason
  | .ok first =>
    let dt := chooseDt first
    match hnative : replayNativeStep route policy method dt input (some first) hints with
    | .error reason => .error reason
    | .ok (output, stages) =>
      match href : replayReferenceStep route method dt input stages with
      | .error reason => .error reason
      | .ok reference => .ok ⟨⟨first, dt, output, stages, reference⟩, hfirst, rfl, hnative, href⟩

/-- Both drivers and report replay share this entry point. The cached first stage is prepared here. -/
def replayCheckedStep {S : Type} (route : Route S) (policy : SpeedPolicy) (method : Method)
    (chooseDt : PreparedStage S → Float) (input : Array S)
    (hints : Option (Array (Array (Array ProbeHint))) := none) : Except String (CheckedStep S) :=
  (certifyCheckedStep route policy method chooseDt input hints).map Subtype.val

theorem verifyRun_sound {S : Type} {route : Route S} {policy : SpeedPolicy} {method : Method}
    {chooseDt : PreparedStage S → Float} {input : Array S}
    {hints : Option (Array (Array (Array ProbeHint)))}
    {step : CheckedStep S}
    (success : replayCheckedStep route policy method chooseDt input hints = .ok step) :
    (prepareStage route policy input (hints.bind (·[0]?)) = .ok step.first ∧
      step.dt = chooseDt step.first ∧
      replayNativeStep route policy method step.dt input (some step.first) hints = .ok (step.output, step.stages)) ∧
    (∃ (g time : ℚ) (volumes : Array ℚ) (decodedInput : Array RefState),
      decoded route.gamma = .ok g ∧ decoded step.dt = .ok time ∧
      route.mesh.cells.mapM (fun c => decoded (route.mesh.measure c)) = .ok volumes ∧
      decodeReferenceInput route input = .ok decodedInput ∧
      ReferenceBinding route method g time volumes decodedInput step.stages step.reference.ledger step.reference.output ∧
      referenceEntropyBound g method decodedInput step.reference.output step.reference.ledger) ∧
    ∀ stage ∈ step.reference.ledger, (∀ c ∈ stage.localCfl, c ≤ 1/2) ∧
      ∀ face ∈ stage.faces, let data := face.data
        RusanovFaceEntropy (Blocks.euler2DDomain data.gamma) (physicalEulerEntropy data.gamma)
          (Mesh2D.Euler.physical data.gamma (castArea data.normal))
          (eulerEntropyFlux data.gamma (castArea data.normal)) data.speed
          (castState data.left) (castState data.right) ∧
        face.evidence.bounds.Encloses data.gamma (castArea data.normal) data.speed
          (castState data.left) (castState data.right) := by
  have checked : checkedStepBinding route policy method chooseDt input hints step := by
    cases h : certifyCheckedStep route policy method chooseDt input hints with
    | error e => simp [replayCheckedStep, h, Except.map] at success
    | ok evidence =>
      have identity : evidence.val = step := by simpa [replayCheckedStep, h, Except.map] using success
      exact identity ▸ evidence.property
  obtain ⟨first, chosen, native, reference⟩ := checked
  obtain ⟨⟨g, time, volumes, decodedInput, hg, ht, hm, hi, binding⟩, faces⟩ :=
    verifyReference_sound reference
  refine ⟨⟨first, chosen, native⟩,
    ⟨g, time, volumes, decodedInput, hg, ht, hm, hi, binding, ?_⟩, faces⟩
  cases method
  · exact replayReferenceCellFE_entropy binding.initialAdmissible binding.composition
  · exact replayReferenceCellSSP_entropy (by exact_mod_cast binding.gammaAdmissible)
      binding.initialAdmissible binding.composition

end CFDLean.Exec.FV.Contracts.EulerFace
