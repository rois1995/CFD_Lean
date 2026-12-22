import CFDLean.Exec.FV.Contracts.EulerBoundary.PhysicalCase
import CFDLean.Exec.FV.Contracts.EulerBoundary.EntropyBalance

/-! Native and exact runs share the indexed lift, scatter, update, and tableau. -/

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Mesh2D (Values Area)
open CartesianEuler (pack)
open scoped E1
open CFDLean.Exec.FV.Contracts

abbrev Cells (α : Type) (n : Nat) := Values (CartesianEuler.State α) n

structure StageFailure where
  problem : FaceFailure
  label : Nat
  face : Option Nat := none
  external : Bool := false
  deriving Repr

def StageFailure.inPass (failure : StageFailure) (pass : RefusalPass) : StageFailure :=
  { failure with problem := failure.problem.inPass pass }

private def stageFail (label : Nat) (reason : String) : StageFailure :=
  { problem := { reason }, label }

structure NativeInterior where
  rate : Float
  transfer : CartesianEuler.State Float

structure NativeForward (mesh : PhysicalMesh)
    (I : Type := NativeInterior) (B : Type := NativeBoundary) (P : Type := Unit) where
  label : Nat
  time : Float
  input : Cells Float mesh.cells
  inside : Values I mesh.inside
  outside : Values B mesh.outside
  rates : Values Float mesh.cells
  output : Cells Float mesh.cells
  prepared : P

inductive NativeVisit (mesh : PhysicalMesh)
    (I : Type := NativeInterior) (B : Type := NativeBoundary) (P : Type := Unit) where
  | forward (stage : NativeForward mesh I B P)
  | blend (label : Nat) (output : Cells Float mesh.cells)

structure ReferenceInterior where
  proof : EulerFace.VerifiedReferenceFace
  precision : List Nat

def ReferenceInterior.coeff (face : ReferenceInterior) : ℚ := face.proof.data.speed

def ReferenceInterior.transfer (face : ReferenceInterior) : CartesianEuler.State ℚ :=
  pack (EulerFace.rationalTransfer face.proof.data.gamma face.proof.data)

theorem ReferenceInterior.tadmor (face : ReferenceInterior) :
    let d := face.proof.data
    let l := EulerFace.castState d.left
    let r := EulerFace.castState d.right
    let a := EulerFace.castArea d.normal
    1 < (d.gamma : ℝ) → 0 < (face.coeff : ℝ) →
    l ∈ Blocks.euler2DDomain d.gamma → r ∈ Blocks.euler2DDomain d.gamma →
    statePairing (entropyVariables d.gamma r - entropyVariables d.gamma l)
        (EulerFace.castState face.transfer.get) ≤
      entropyPotential d.gamma a r - entropyPotential d.gamma a l := by
  dsimp only
  intro gamma rate left right
  have binding : EulerFace.castState face.transfer.get =
      Multidimensional.rusanovTransfer
        (Mesh2D.Euler.physical face.proof.data.gamma (EulerFace.castArea face.proof.data.normal))
        face.coeff (EulerFace.castState face.proof.data.left) (EulerFace.castState face.proof.data.right) := by
    unfold ReferenceInterior.transfer
    rw [CartesianEuler.unpack_pack]
    funext k
    exact EulerFace.transfer_cast _ _ k
  rw [binding]
  exact rusanovBar_implies_tadmor _ gamma rate left right
    (EulerFace.checkReferenceFace_sound face.proof.data face.proof.checked).1

def referenceModel (gamma : ℚ) : Model ℚ (Area ℚ) (CartesianEuler.State ℚ) :=
  CartesianEuler.model gamma abs (fun _ => 0) max (fun u => admissibleQ gamma u.get)


def referenceAdvance (mesh : PhysicalMesh) (gamma dt : ℚ) (u : Cells ℚ mesh.cells)
    (inside : Values ReferenceInterior mesh.inside) (outside : Values ReferenceBoundary mesh.outside) :
    Cells ℚ mesh.cells :=
  Fixed2D.advanceFromTransfers mesh.exact mesh.exactTopology (referenceModel gamma) 1 dt u
    (inside.map (·.transfer)) (outside.map (·.transfer))

def ReferenceInterior.matches (face : ReferenceInterior) (g : ℚ) (area : Area ℚ)
    (left right : CartesianEuler.State ℚ) : Prop :=
  let d := face.proof.data
  d.gamma = g ∧ d.normal = area ∧ 0 < d.speed ∧
    (∀ k : Fin 4, d.left k = left.get k) ∧ (∀ k : Fin 4, d.right k = right.get k)

instance (face : ReferenceInterior) (g : ℚ) (area : Area ℚ) (left right : CartesianEuler.State ℚ) :
    Decidable (face.matches g area left right) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ (∀ _ : Fin 4, _) ∧ (∀ _ : Fin 4, _)))

private def CheckedCells {n : Nat} (gamma : ℚ) (u : Cells ℚ n) : Prop :=
  ∀ i : Fin n, admissibleQ gamma (u.get i).get = true

private instance {n : Nat} (gamma : ℚ) (u : Cells ℚ n) : Decidable (CheckedCells gamma u) :=
  inferInstanceAs (Decidable (∀ _ : Fin n, _))

def DirectWallTransfer {mesh : PhysicalMesh} (g : ℚ) (u : Cells ℚ mesh.cells)
    (out : Values ReferenceBoundary mesh.outside) (f : Fin mesh.outside) : Prop :=
  let geometry := mesh.exact.boundary[f]
  out[f].resolved.name = "slip-wall-pressure" →
    out[f].transfer = pack (pressureWall (Mesh2D.Euler.pressure g (u.get geometry.1).get) geometry.2)

instance {mesh : PhysicalMesh} (g : ℚ) (u : Cells ℚ mesh.cells)
    (out : Values ReferenceBoundary mesh.outside) (f : Fin mesh.outside) :
    Decidable (DirectWallTransfer g u out f) :=
  inferInstanceAs (Decidable ((_ : String) = _ → (_ : CartesianEuler.State ℚ) = _))


structure ReferenceForward (mesh : PhysicalMesh) where
  label : Nat
  time : ℚ
  gamma : ℚ
  dt : ℚ
  input : Cells ℚ mesh.cells
  inside : Values ReferenceInterior mesh.inside
  outside : Values ReferenceBoundary mesh.outside
  rates : Values ℚ mesh.cells
  output : Cells ℚ mesh.cells
  outputSound : output = referenceAdvance mesh gamma dt input inside outside
  gammaSound : 1 < gamma
  dtSound : 0 < dt
  inputSound : CheckedCells gamma input
  outputAdmissible : CheckedCells gamma output
  insideSound : ∀ f : Fin mesh.inside,
    let record := mesh.exact.interior[f]
    inside[f].matches gamma record.area (input.get record.owner) (input.get record.neighbor)
  wallSound : ∀ f : Fin mesh.outside, DirectWallTransfer gamma input outside f


theorem replayBoundaryStep_sound {mesh : PhysicalMesh} (stage : ReferenceForward mesh) :
    stage.output = referenceAdvance mesh stage.gamma stage.dt stage.input stage.inside stage.outside :=
  stage.outputSound

inductive ReferenceVisit (mesh : PhysicalMesh) where
  | forward (stage : ReferenceForward mesh)
  | blend (label : Nat) (output : Cells ℚ mesh.cells)

def blendPacked {α : Type} {n : Nat} {A : Type}
    (model : Model α A (CartesianEuler.State α))
    (a : α) (left : Cells α n) (b : α) (right : Cells α n) : Cells α n :=
  Vector.ofFn fun i => model.add (model.scale a left[i]) (model.scale b right[i])

private def selectedRates {α : Type} [Zero α] [OfNat α 2] [Mul α] [Div α] [Add α]
    {n ni nb : Nat} (mesh : Mesh2D.Mesh α n ni nb) (view : Indexed2D.Topology α n ni nb)
    (inside : Values α ni) (outside : Values α nb) : Values α n :=
  let rates := cellRates (Indexed2D.cellIndex mesh view) 2 (Indexed2D.faceValues inside.get outside.get)
  rates.cast (by simp [Indexed2D.mesh])

private def nativeModel (gamma : Float) : Model Float (Area Float) (CartesianEuler.State Float) :=
  CartesianEuler.model gamma Float.abs Float.sqrt max (admissibleFloat gamma)


def nativeInteriorWith {E : Type} (model : Model Float (Area Float) (CartesianEuler.State Float))
    (select : Area Float → CartesianEuler.State Float → CartesianEuler.State Float →
      Except FaceFailure (Float × E))
    (area : Area Float) (left right : CartesianEuler.State Float) : Except FaceFailure (NativeInterior × E) := do
  let (rate, evidence) ← select area left right
  let exact ← exactWord rate
  unless 0 < exact do throw { reason := "nonpositive-face-rate" }
  let transfer := fixedRusanov model rate area left right
  unless transfer.toArray.all Float.isFinite do throw { reason := "nonfinite-transfer" }
  return (⟨rate, transfer⟩, evidence)

private def nativeInterior (model : Model Float (Area Float) (CartesianEuler.State Float))
    (area : Area Float) (left right : CartesianEuler.State Float) : Except FaceFailure NativeInterior :=
  Prod.fst <$> nativeInteriorWith model (fun a l r => pure (model.speed a l r, ())) area left right

private def admissibleWords (gamma : ℚ) (u : CartesianEuler.State Float) : Bool :=
  (exactState u).toOption.any (admissibleQ gamma)

/-- The two values consumed by the shared CFL check and scatter. The preparation
may retain a richer witness, such as the branch and transfer at each boundary node. -/
structure NativeFaceAccess (Face : Type) where
  rate : Face → Float
  transfer : Face → CartesianEuler.State Float

abbrev NativeFacePreparation (c : PhysicalConfig) (I B P : Type) :=
  Model Float (Area Float) (CartesianEuler.State Float) → Nat → Float →
    Cells Float c.mesh.cells → Except StageFailure (Values I c.mesh.inside × Values B c.mesh.outside × P)

private def firstOrderNativeFaces (c : PhysicalConfig) : NativeFacePreparation c NativeInterior NativeBoundary Unit :=
  fun model label time u => do
    let mesh := c.mesh.native
    let view := c.mesh.nativeTopology
    let traces := Fixed2D.firstTraces mesh view model (CartesianEuler.components Float) u
    let inside ← Vector.ofFnM fun f : Fin c.mesh.inside => do
      (nativeInterior model mesh.interior[f].area (traces (.inl (f, false))) (traces (.inl (f, true)))).mapError
        fun problem => ⟨problem, label, some f.val, false⟩
    let outside ← Vector.ofFnM fun f : Fin c.mesh.outside => do
      (prepareNativeBoundary model c.gamma mesh.boundary[f].2 (traces (.inr f))
        (c.patch f).policy (c.sampleAt f c.mesh.sampling[f] time)).mapError fun problem => ⟨problem, label, some f.val, true⟩
    return (inside, outside, ())

structure NativePrepared (mesh : PhysicalMesh) (I B P : Type) where
  label : Nat
  time : Float
  input : Cells Float mesh.cells
  inside : Values I mesh.inside
  outside : Values B mesh.outside
  rates : Values Float mesh.cells
  context : P

/-- Cache the actual first stage for planning, then consume exactly the same rates
and transfers when the planned visit is applied. -/
def prepareNativeForward {I B P : Type} (c : PhysicalConfig) (prepare : NativeFacePreparation c I B P)
    (internal : NativeFaceAccess I) (boundary : NativeFaceAccess B)
    (label : Nat) (time : Float) (u : Cells Float c.mesh.cells) :
    Except StageFailure (NativePrepared c.mesh I B P) := do
  let mesh := c.mesh.native
  let view := c.mesh.nativeTopology
  let model := nativeModel c.gamma
  unless u.toArray.all (fun cell => model.testAdmissible cell && admissibleWords c.gammaExact cell) do
    throw (stageFail label "inadmissible-fe-input")
  let (inside, outside, prepared) ← (prepare model label time u).mapError fun failure =>
    { failure with problem := failure.problem.atTime time }
  if c.dimension == 1 then
    unless u.toArray.all (fun value => value[2] == 0) &&
      inside.toArray.all (fun face => (internal.transfer face)[2] == 0) &&
      outside.toArray.all (fun face => (boundary.transfer face)[2] == 0) do
      throw (stageFail label "native-line-transverse-transfer")
  let rates := selectedRates mesh view (inside.map internal.rate) (outside.map boundary.rate)
  return ⟨label, time, u, inside, outside, rates, prepared⟩

private def applyNativeForward {I B P : Type} (c : PhysicalConfig)
    (internal : NativeFaceAccess I) (boundary : NativeFaceAccess B)
    (dt cflMax : Float) (prepared : NativePrepared c.mesh I B P) :
    Except StageFailure (NativeForward c.mesh I B P) := do
  let ⟨label, time, u, inside, outside, rates, context⟩ := prepared
  let mesh := c.mesh.native
  let view := c.mesh.nativeTopology
  let model := nativeModel c.gamma
  let maximum := (maximumCellRate rates).1
  unless rates.toArray.all Float.isFinite && dt*maximum ≤ cflMax do
    throw (stageFail label "stage-cfl-mismatch")
  let output := Fixed2D.advanceFromTransfers mesh view model 1 dt u
    (inside.map internal.transfer) (outside.map boundary.transfer)
  unless output.toArray.all (fun cell => model.testAdmissible cell && admissibleWords c.gammaExact cell) do
    throw (stageFail label "inadmissible-fe-output")
  if c.dimension == 1 && !output.toArray.all (fun value => value[2] == 0) then
    throw (stageFail label "native-line-transverse-output")
  return ⟨label, time, u, inside, outside, rates, output, context⟩

/-- The state and an optional method-specific ledger travel through the same
tableau slots. The ledger hooks cannot replace a state or an applied transfer. -/
def nativeStepWithPayload {I B P Ledger : Type} (c : PhysicalConfig)
    (prepare : Ledger → NativeFacePreparation c I B P)
    (internal : NativeFaceAccess I) (boundary : NativeFaceAccess B)
    (forwardLedger : Float → Ledger → NativeForward c.mesh I B P → Except StageFailure Ledger)
    (blendLedger : Nat → Float → (Cells Float c.mesh.cells × Ledger) →
      Float → (Cells Float c.mesh.cells × Ledger) → Cells Float c.mesh.cells → Except StageFailure Ledger)
    (time dt cflMax : Float) (tableau : ShuOsherTableau Float)
    (u : Cells Float c.mesh.cells) (initialLedger : Ledger)
    (first : Option (NativePrepared c.mesh I B P) := none) :
    Except StageFailure ((Cells Float c.mesh.cells × Ledger) × Array (NativeVisit c.mesh I B P)) :=
  (runTableau (M := StateT (Array (NativeVisit c.mesh I B P)) (Except StageFailure)) tableau
    (fun a t dt => t + a*dt)
    (fun label t dt (state, ledger) => do
      let prepared ← liftM <| do
        if let some saved := first.filter (fun _ => label.val == 0) then
          let stateWords (cells : Cells Float c.mesh.cells) :=
            cells.toArray.map (fun (v : CartesianEuler.State Float) => v.toArray.map Float.toBits)
          unless saved.label == label.val && saved.time.toBits == t.toBits &&
              stateWords saved.input == stateWords state do
            throw (stageFail label.val "prepared-stage-input-mismatch")
          pure saved
        else
          prepareNativeForward c (prepare ledger) internal boundary label.val t state
      let stage ← liftM (applyNativeForward c internal boundary dt cflMax prepared)
      let next ← liftM (forwardLedger dt ledger stage)
      modify (·.push (.forward stage))
      return (stage.output, next))
    (fun label a left b right => do
      let blended := blendPacked (nativeModel c.gamma) a left.1 b right.1
      unless blended.toArray.all (fun cell => admissibleFloat c.gamma cell && admissibleWords c.gammaExact cell) do
        throw (stageFail label.val "inadmissible-blend-output")
      let next ← liftM (blendLedger label.val a left b right blended)
      modify (·.push (.blend label.val blended))
      return (blended, next))
    time dt (u, initialLedger)).run #[]

def nativeStepWith {I B P : Type} (c : PhysicalConfig) (prepare : NativeFacePreparation c I B P)
    (internal : NativeFaceAccess I) (boundary : NativeFaceAccess B)
    (time dt cflMax : Float) (tableau : ShuOsherTableau Float) (u : Cells Float c.mesh.cells)
    (first : Option (NativePrepared c.mesh I B P) := none) :
    Except StageFailure (Cells Float c.mesh.cells × Array (NativeVisit c.mesh I B P)) := do
  let ((out, ()), visits) ← nativeStepWithPayload c (fun _ => prepare) internal boundary
    (fun _ _ _ => pure ()) (fun _ _ _ _ _ _ => pure ()) time dt cflMax tableau u () first
  return (out, visits)

def nativeStep (c : PhysicalCase) (time : Float) (u : Cells Float c.mesh.cells) :
    Except StageFailure (Cells Float c.mesh.cells × Array (NativeVisit c.mesh)) :=
  nativeStepWith c.config (firstOrderNativeFaces c.config) ⟨NativeInterior.rate, NativeInterior.transfer⟩
    ⟨NativeBoundary.coefficient, NativeBoundary.transfer⟩ time c.dt c.cflMax c.method.tableau u

private def faceCheckReason : EulerFace.FaceRefusal → String
  | .ambiguousAdmissibility | .ambiguousDefect _ => "interval-inconclusive"
  | .positiveDefect _ => "positive-interior-entropy-defect"
  | .inadmissibleEndpoint => "inadmissible-reference-endpoint"
  | .inadmissibleBar => "inadmissible-reference-bar"
  | .nonpositiveRate => "nonpositive-face-rate"
  | .interval reason => s!"interval-{reprStr reason}"

private def referenceInterior (gamma : ℚ) (area : Area ℚ) (left right : CartesianEuler.State ℚ) (native : NativeInterior) :
    Except FaceFailure ReferenceInterior := do
  let rate ← exactWord native.rate
  let data : EulerFace.FaceData := ⟨gamma, area, rate, left.get, right.get⟩
  match checked : (EulerFace.checkReferenceFace data).result with
  | .ok evidence => return ⟨⟨data, evidence, checked⟩, (EulerFace.checkReferenceFace data).precisions⟩
  | .error reason => throw { reason := faceCheckReason reason }

private def referenceForward (c : PhysicalCase) (label : Nat) (time dt : ℚ)
    (u : Cells ℚ c.mesh.cells) (hint : NativeForward c.mesh) :
    Except StageFailure (ReferenceForward c.mesh) := do
  let mesh := c.mesh.exact
  let view := c.mesh.exactTopology
  let model := referenceModel c.gammaExact
  unless E1.value hint.time == some time do throw (stageFail label "reference-stage-time-mismatch")
  let Decidable.isTrue hgamma := (inferInstance : Decidable (1 < c.gammaExact)) |
    throw (stageFail label "inadmissible-reference-gamma")
  let Decidable.isTrue hdt := (inferInstance : Decidable (0 < dt)) |
    throw (stageFail label "inadmissible-reference-timestep")
  let Decidable.isTrue inputSound := (inferInstance : Decidable (CheckedCells c.gammaExact u)) |
    throw (stageFail label "inadmissible-reference-input")
  let traces := Fixed2D.firstTraces mesh view model (CartesianEuler.components ℚ) u
  let inside ← Vector.ofFnM fun f : Fin c.mesh.inside =>
    (referenceInterior c.gammaExact mesh.interior[f].area
      (traces (.inl (f, false))) (traces (.inl (f, true))) hint.inside[f]).mapError
      fun problem => ⟨problem, label, some f.val, false⟩
  let outside ← Vector.ofFnM fun f : Fin c.mesh.outside =>
    (prepareReferenceBoundary model c.gammaExact mesh.boundary[f].2 (traces (.inr f)) hint.outside[f]).mapError
      fun problem => ⟨problem, label, some f.val, true⟩
  let outerRates ← hint.outside.mapM fun f => (exactWord f.coefficient).mapError fun problem =>
    ⟨problem, label, none, true⟩
  let rates := selectedRates mesh view (inside.map (·.coeff)) outerRates
  unless dt*(maximumCellRate rates).1 ≤ c.cflExact do
    throw (stageFail label "reference-stage-cfl-mismatch")
  let output := referenceAdvance c.mesh c.gammaExact dt u inside outside
  if c.dimension == 1 then
    unless u.toArray.all (fun value => value[2] == 0) &&
      inside.toArray.all (fun face => face.transfer[2] == 0) &&
      outside.toArray.all (fun face => face.transfer[2] == 0) &&
      output.toArray.all (fun value => value[2] == 0) do
      throw (stageFail label "reference-line-transverse-invariant")
  let Decidable.isTrue outputSound := (inferInstance : Decidable (CheckedCells c.gammaExact output)) |
    throw (stageFail label "inadmissible-reference-output")
  let Decidable.isTrue insideSound :=
    (inferInstance : Decidable (∀ f : Fin c.mesh.inside, let record := mesh.interior[f]
      inside[f].matches c.gammaExact record.area (u.get record.owner) (u.get record.neighbor))) |
    throw (stageFail label "reference-interior-binding")
  let Decidable.isTrue wallSound :=
    (inferInstance : Decidable (∀ f : Fin c.mesh.outside, DirectWallTransfer c.gammaExact u outside f)) |
    throw (stageFail label "reference-wall-binding")
  return ⟨label, time, c.gammaExact, dt, u, inside, outside, rates, output, rfl,
    hgamma, hdt, inputSound, outputSound, insideSound, wallSound⟩

def referenceStep (c : PhysicalCase) (time : ℚ) (u : Cells Float c.mesh.cells)
    (native : Array (NativeVisit c.mesh)) :
    Except StageFailure (Cells ℚ c.mesh.cells × Array (ReferenceVisit c.mesh)) := do
  let start ← u.mapM fun cell => ((pack <$> exactState cell)).mapError fun problem =>
    ⟨problem, 0, none, false⟩
  (runTableau (M := StateT (Array (ReferenceVisit c.mesh)) (Except StageFailure)) c.method.tableau
    (fun a t dt => t + a*dt)
    (fun label t dt state => do
      let some (.forward hint) := native[label.val]? | throw (stageFail label.val "missing-native-stage")
      let stage ← liftM (referenceForward c label.val t dt state hint)
      modify (·.push (.forward stage))
      return stage.output)
    (fun label a left b right => do
      let blended := blendPacked (referenceModel c.gammaExact) a left b right
      unless blended.toArray.all (fun cell => admissibleQ c.gammaExact cell.get) do
        throw (stageFail label.val "inadmissible-reference-blend")
      modify (·.push (.blend label.val blended))
      return blended)
    time c.dtExact start).run #[]

end CFDLean.Exec.FV.Contracts.EulerBoundary
