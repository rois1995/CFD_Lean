import CFDLean.Exec.FV.Contracts.EulerFace.StageEvidence
import CFDLean.Exec.FV.Contracts.EulerFace.Thermodynamics

/-! Comparator statements for the F7 real and decoded-face guarantees. -/

namespace CFDLean.Verification.F7Statements

open CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.FV1D Mesh2D
open Contracts.EulerFace Contracts.Multidimensional E1.Interval
open scoped BigOperators

def NativeThermodynamics : Prop :=
  ∀ (g : ℝ) (u : EulerState ℝ) (v : Mesh2D.Euler.State ℝ),
    ((lineState u).toPrimitive g).entropyDensity g = eulerLineEntropy g u ∧
    ((planarState v).toPrimitive g).entropyDensity g = physicalEulerEntropy g v

def NormalPressure : Prop :=
  ∀ (g : ℝ) (u : Mesh2D.Euler.State ℝ) (n : Vector 2), squareSum n = 1 →
    ((planarState u).normalProjection n).pressure g = Mesh2D.Euler.pressure g u

def RealLogEnclosure : Prop :=
  ∀ (p n : Nat) {box : E1.Interval.Dyadic} {q : ℝ}, box.Contains q →
    Encloses (logInterval p n box) (Real.log q)

def NativeFace : Prop :=
  ∀ (data : FaceData) {report : FaceEvidence}, (checkNativeFace data).result = .ok report →
    RusanovFaceEntropy (Contracts.Blocks.euler2DDomain data.gamma) (physicalEulerEntropy data.gamma)
      (Mesh2D.Euler.physical data.gamma (castArea data.normal))
      (eulerEntropyFlux data.gamma (castArea data.normal)) data.speed
      (castState data.left) (castState data.right) ∧
    report.bounds.Encloses data.gamma (castArea data.normal) data.speed
      (castState data.left) (castState data.right)

def EndpointSpeeds : Prop :=
  ∀ (g : Float) (face : Area Float) (l r : EulerState Float) (u v : Mesh2D.Euler.State Float),
    lineEndpointCoefficient g l r = (FV1D.euler 1 2 g Float.abs Float.sqrt Scalar.max).speed l r ∧
    cartesianEndpointCoefficient g face u v = Mesh2D.Euler.waveSpeed g Float.abs Float.sqrt max face u v

def BoundedWave : Prop :=
  ∀ (p : Nat) (data : FaceData) (length : ℚ) {result : WaveChoice},
    selectWaveBound p data length = .ok result → ∀ {root : ℝ},
    pressureResidual data.gamma (normalData data.gamma data.normal data.left).primitive
      (normalData data.gamma data.normal data.right).primitive root = 0 →
    (∃ q, E1.value result.coefficient = some q ∧ result.effectiveSpeed = q / length ∧ 0 < q) ∧
      waveRadius data.gamma (normalData data.gamma data.normal data.left).primitive
        (normalData data.gamma data.normal data.right).primitive root ≤ (result.effectiveSpeed : ℝ)

def GreedyFace : Prop :=
  ∀ {data : FaceData} {length : ℚ} {choice : GreedyChoice data length}, selectGreedy data length = .ok choice →
    RusanovFaceEntropy (Contracts.Blocks.euler2DDomain data.gamma) (physicalEulerEntropy data.gamma)
      (Mesh2D.Euler.physical data.gamma (castArea data.normal))
      (eulerEntropyFlux data.gamma (castArea data.normal)) choice.selected.effectiveSpeed
      (castState data.left) (castState data.right) ∧
    choice.selected.evidence.bounds.Encloses data.gamma (castArea data.normal) choice.selected.effectiveSpeed
      (castState data.left) (castState data.right)

def SelectedFE (I : Type) [Fintype I] : Prop :=
  ∀ (faces : EulerCellFaces I 4) {g factor : ℝ}, 1 < g → ∀ {u : RealState},
    u ∈ Contracts.Blocks.euler2DDomain g → 0 ≤ factor → (∀ i, 0 ≤ faces.length i) → (∀ i, 0 < faces.rate i) →
    (∑ i, faces.weight factor i) ≤ 1 → (∑ i, faces.length i • faces.physical i u) = 0 →
    (∑ i, faces.length i * faces.normalFlux i u) = 0 →
    (∀ i, RusanovFaceEntropy (Contracts.Blocks.euler2DDomain g) (physicalEulerEntropy g)
      (faces.physical i) (faces.normalFlux i) (faces.rate i) u (faces.neighbor i)) →
    faces.advance factor u ∈ Contracts.Blocks.euler2DDomain g ∧ physicalEulerEntropy g (faces.advance factor u) ≤
      physicalEulerEntropy g u - factor * ∑ i, faces.length i *
        rusanovEntropyFlux (physicalEulerEntropy g) (faces.normalFlux i) (faces.rate i) u (faces.neighbor i)

def SelectedSSP : Prop :=
  ∀ {g : ℝ}, 1 < g → ∀ {u u₁ u₂ u₄ : RealState},
    u ∈ Contracts.Blocks.euler2DDomain g → u₂ ∈ Contracts.Blocks.euler2DDomain g →
    u₄ ∈ Contracts.Blocks.euler2DDomain g → ∀ {loss₀ loss₁ loss₃ : ℝ},
    physicalEulerEntropy g u₁ ≤ physicalEulerEntropy g u - loss₀ →
    physicalEulerEntropy g u₂ ≤ physicalEulerEntropy g u₁ - loss₁ →
    physicalEulerEntropy g u₄ ≤ physicalEulerEntropy g ((3/4 : ℝ) • u + (1/4 : ℝ) • u₂) - loss₃ →
    let out := (1/3 : ℝ) • u + (2/3 : ℝ) • u₄
    out ∈ Contracts.Blocks.euler2DDomain g ∧ physicalEulerEntropy g out ≤
      physicalEulerEntropy g u - (loss₀ + loss₁)/6 - (2/3) * loss₃

def EndpointTransfers : Prop :=
  ∀ (gamma area₁ : Float) (area₂ : Area Float)
    (lineValid : FV1D.EulerState Float → Bool) (planarValid : CartesianEuler.State Float → Bool)
    (l r : FV1D.EulerState Float) (u v : CartesianEuler.State Float),
    let line := FV1D.Compatibility.eulerProfileModel gamma Float.sqrt lineValid
    let planar := CartesianEuler.model gamma Float.abs Float.sqrt max planarValid
    rusanov (fixedSpeed line (line.speed area₁ l r)) Scalar.half area₁ l r =
      rusanov line Scalar.half area₁ l r ∧
    rusanov (fixedSpeed planar (planar.speed area₂ u v)) Scalar.half area₂ u v =
      rusanov planar Scalar.half area₂ u v

def ReferenceReplaySound (S : Type) : Prop :=
  ∀ {route : Route S} {policy : SpeedPolicy} {method : Contracts.EulerFace.Method}
    {chooseDt : PreparedStage S → Float} {input : Array S}
    {hints : Option (Array (Array (Array ProbeHint)))}
    {step : CheckedStep S},
    replayCheckedStep route policy method chooseDt input hints = .ok step →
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
        RusanovFaceEntropy (Contracts.Blocks.euler2DDomain data.gamma) (physicalEulerEntropy data.gamma)
          (Mesh2D.Euler.physical data.gamma (castArea data.normal))
          (eulerEntropyFlux data.gamma (castArea data.normal)) data.speed
          (castState data.left) (castState data.right) ∧
        face.evidence.bounds.Encloses data.gamma (castArea data.normal) data.speed
          (castState data.left) (castState data.right)

end CFDLean.Verification.F7Statements
