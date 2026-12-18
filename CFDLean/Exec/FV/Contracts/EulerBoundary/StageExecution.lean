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

private def stageFail (label : Nat) (reason : String) : StageFailure :=
  { problem := { reason }, label }

structure NativeInterior where
  rate : Float
  transfer : CartesianEuler.State Float

structure NativeForward (mesh : PhysicalMesh) where
  label : Nat
  time : Float
  input : Cells Float mesh.cells
  inside : Values NativeInterior mesh.inside
  outside : Values NativeBoundary mesh.outside
  rates : Values Float mesh.cells
  output : Cells Float mesh.cells

inductive NativeVisit (mesh : PhysicalMesh) where
  | forward (stage : NativeForward mesh)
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

private def referenceModel (gamma : ℚ) : Model ℚ (Area ℚ) (CartesianEuler.State ℚ) :=
  CartesianEuler.model gamma abs (fun _ => 0) max (fun u => admissibleQ gamma u.get)


def referenceAdvance (mesh : PhysicalMesh) (gamma dt : ℚ) (u : Cells ℚ mesh.cells)
    (inside : Values ReferenceInterior mesh.inside) (outside : Values ReferenceBoundary mesh.outside) :
    Cells ℚ mesh.cells :=
  Fixed2D.advanceFromTransfers mesh.exact mesh.exactTopology (referenceModel gamma) 1 dt u
    (inside.map (·.transfer)) (outside.map (·.transfer))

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

theorem replayBoundaryStep_sound {mesh : PhysicalMesh} (stage : ReferenceForward mesh) :
    stage.output = referenceAdvance mesh stage.gamma stage.dt stage.input stage.inside stage.outside :=
  stage.outputSound

inductive ReferenceVisit (mesh : PhysicalMesh) where
  | forward (stage : ReferenceForward mesh)
  | blend (label : Nat) (output : Cells ℚ mesh.cells)

private def blendPacked {α : Type} {n : Nat} {A : Type}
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


private def nativeInterior (model : Model Float (Area Float) (CartesianEuler.State Float))
    (area : Area Float) (left right : CartesianEuler.State Float) : Except FaceFailure NativeInterior := do
  let rate := model.speed area left right
  let exact ← exactWord rate
  unless 0 < exact do throw { reason := "nonpositive-face-rate" }
  let transfer := fixedRusanov model rate area left right
  unless transfer.toArray.all Float.isFinite do throw { reason := "nonfinite-transfer" }
  return ⟨rate, transfer⟩

private def admissibleWords (gamma : ℚ) (u : CartesianEuler.State Float) : Bool :=
  (exactState u).toOption.any (admissibleQ gamma)

private def nativeForward (c : PhysicalCase) (label : Nat) (time dt : Float)
    (u : Cells Float c.mesh.cells) : Except StageFailure (NativeForward c.mesh) := do
  let mesh := c.mesh.native
  let view := c.mesh.nativeTopology
  let model := nativeModel c.gamma
  unless u.toArray.all (fun cell => model.testAdmissible cell && admissibleWords c.gammaExact cell) do
    throw (stageFail label "inadmissible-fe-input")
  let traces := Fixed2D.firstTraces mesh view model (CartesianEuler.components Float) u
  let inside ← Vector.ofFnM fun f : Fin c.mesh.inside => do
    (nativeInterior model mesh.interior[f].area (traces (.inl (f, false))) (traces (.inl (f, true)))).mapError
      fun problem => ⟨problem, label, some f.val, false⟩
  let outside ← Vector.ofFnM fun f : Fin c.mesh.outside => do
    (prepareNativeBoundary model c.gamma mesh.boundary[f].2 (traces (.inr f))
      (c.patch f).policy (c.sample f time)).mapError fun problem => ⟨problem, label, some f.val, true⟩
  let rates := selectedRates mesh view (inside.map (·.rate)) (outside.map (·.coefficient))
  let maximum := (maximumCellRate rates).1
  unless rates.toArray.all Float.isFinite && dt*maximum ≤ c.cflMax do
    throw (stageFail label "stage-cfl-mismatch")
  let output := Fixed2D.advanceFromTransfers mesh view model 1 dt u
    (inside.map (·.transfer)) (outside.map (·.transfer))
  unless output.toArray.all (fun cell => model.testAdmissible cell && admissibleWords c.gammaExact cell) do
    throw (stageFail label "inadmissible-fe-output")
  return ⟨label, time, u, inside, outside, rates, output⟩

def nativeStep (c : PhysicalCase) (time : Float) (u : Cells Float c.mesh.cells) :
    Except StageFailure (Cells Float c.mesh.cells × Array (NativeVisit c.mesh)) :=
  (runTableau (M := StateT (Array (NativeVisit c.mesh)) (Except StageFailure)) c.method.tableau
    (fun a t dt => t + a*dt)
    (fun label t dt state => do
      let stage ← liftM (nativeForward c label.val t dt state)
      modify (·.push (.forward stage))
      return stage.output)
    (fun label a left b right => do
      let blended := blendPacked (nativeModel c.gamma) a left b right
      unless blended.toArray.all (fun cell => admissibleFloat c.gamma cell && admissibleWords c.gammaExact cell) do
        throw (stageFail label.val "inadmissible-blend-output")
      modify (·.push (.blend label.val blended))
      return blended)
    time c.dt u).run #[]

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
  unless u.toArray.all model.testAdmissible do throw (stageFail label "inadmissible-reference-input")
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
  unless output.toArray.all model.testAdmissible do throw (stageFail label "inadmissible-reference-output")
  return ⟨label, time, c.gammaExact, dt, u, inside, outside, rates, output, rfl⟩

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
