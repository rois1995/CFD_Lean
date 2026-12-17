import CFDLean.Exec.FV.Contracts.EulerFace.WaveNative
import CFDLean.Exec.FV.Contracts.EulerFace.ReciprocalEntropy

/-! Bounded greedy search with acceptance at the decoded coefficient actually used by the transfer. -/

namespace CFDLean.Exec.FV.Contracts.EulerFace

structure CheckedCoefficient (data : FaceData) (length : ℚ) where
  word : Float
  effectiveSpeed : ℚ
  evidence : FaceEvidence
  precisions : List Nat
  positive : 0 < effectiveSpeed
  binding : ∃ q, E1.value word = some q ∧ effectiveSpeed = q / length
  checked : (checkNativeFace {data with speed := effectiveSpeed}).result = .ok evidence

private def checkCoefficientUsing (data : FaceData) (checker : PreparedNativeFace data)
    (length : ℚ) (coefficient : Float) :
    Except FaceRefusal (CheckedCoefficient data length) :=
  if hl : 0 < length then
    match decoded : E1.value coefficient with
    | none => .error (.interval .nonfinite)
    | some q =>
      if hq : 0 < q then
        let s := q / length
        let report := checker.evaluate s
        match h : report.result with
        | .ok proof => .ok ⟨coefficient, s, proof, report.precisions, div_pos hq hl, ⟨q, decoded, rfl⟩, by simpa only [report, checker.agrees] using h⟩
        | .error reason => .error reason
      else .error .nonpositiveRate
  else .error (.interval .invalidParameters)

def checkCoefficient (data : FaceData) (length : ℚ) (coefficient : Float) :
    Except FaceRefusal (CheckedCoefficient data length) :=
  checkCoefficientUsing data ⟨fun a => checkNativeFace {data with speed := a}, fun _ => rfl⟩ length coefficient

theorem CheckedCoefficient.sound {data : FaceData} {length : ℚ} (result : CheckedCoefficient data length) :
    Multidimensional.RusanovFaceEntropy (FV.Contracts.Blocks.euler2DDomain data.gamma)
      (Multidimensional.physicalEulerEntropy data.gamma)
      (Mesh2D.Euler.physical data.gamma (castArea data.normal))
      (Multidimensional.eulerEntropyFlux data.gamma (castArea data.normal)) result.effectiveSpeed
        (castState data.left) (castState data.right) ∧
      result.evidence.bounds.Encloses data.gamma (castArea data.normal) result.effectiveSpeed
        (castState data.left) (castState data.right) := by
  let candidate : FaceData := {data with speed := result.effectiveSpeed}
  have accepted : (checkNativeFace candidate).result = .ok result.evidence := result.checked
  exact @checkNativeFace_sound candidate result.evidence accepted

inductive ProbeOutcome where
  | feasible | refused | inconclusive | rounding | noImprovement
  deriving DecidableEq, Repr

structure Probe where
  reciprocal : ℚ
  coefficient : Option UInt64
  outcome : ProbeOutcome

private def probe (data : FaceData) (checker : PreparedNativeFace data) (length xi : ℚ) (best : CheckedCoefficient data length) :
    Probe × Option {new : CheckedCoefficient data length // new.effectiveSpeed < best.effectiveSpeed} :=
  match roundUpCoefficient (length / xi) with
  | .error _ => (⟨xi, none, .rounding⟩, none)
  | .ok coefficient =>
    let bits := some coefficient.toBits
    match checkCoefficientUsing data checker length coefficient with
    | .error .ambiguousAdmissibility | .error (.ambiguousDefect _) | .error (.interval _) =>
      (⟨xi, bits, .inconclusive⟩, none)
    | .error _ => (⟨xi, bits, .refused⟩, none)
    | .ok candidate =>
      if better : candidate.effectiveSpeed < best.effectiveSpeed then
        (⟨xi, bits, .feasible⟩, some ⟨candidate, better⟩)
      else (⟨xi, bits, .noImprovement⟩, none)

structure GreedyChoice (data : FaceData) (length : ℚ) where
  seed : WaveChoice
  seedPrecisions : List Nat
  selected : CheckedCoefficient data length
  probes : Array Probe

def reciprocal (speed : ℚ) : ℚ := 1 / speed

private def search (data : FaceData) (checker : PreparedNativeFace data) (length : ℚ) (best : CheckedCoefficient data length)
    (hi : ℚ) (probes : Array Probe) : Nat → CheckedCoefficient data length × Array Probe
  | 0 => (best, probes)
  | remaining + 1 =>
    let lo := reciprocal best.effectiveSpeed
    if hi ≤ lo then (best, probes) else
      let xi := (lo + hi) / 2
      let (record, result) := probe data checker length xi best
      match result with
      | none => search data checker length best xi (probes.push record) remaining
      | some improved => search data checker length improved.val hi (probes.push record) remaining

inductive GreedyRefusal where
  | wave (reason : WaveRefusal)
  | seed (reason : FaceRefusal)

def waveSeed (data : FaceData) (length : ℚ) : Except WaveRefusal (WaveChoice × List Nat) :=
  match selectWaveBound 160 data length with
  | .ok picked => .ok (picked, [160])
  | .error .ambiguousVacuum | .error .pressureBudget =>
    (selectWaveBound 320 data length).map fun picked => (picked, [160, 320])
  | .error error => .error error

def selectGreedy (data : FaceData) (length : ℚ) : Except GreedyRefusal (GreedyChoice data length) := do
  let (seed, precisions) ← (waveSeed data length).mapError .wave
  let checker := prepareNativeFace data
  let start ← (checkCoefficientUsing data checker length seed.coefficient).mapError .seed
  let hi := 4 * reciprocal start.effectiveSpeed
  let (edge, candidate) := probe data checker length hi start
  match candidate with
  | some improved => return ⟨seed, precisions, improved.val, #[edge]⟩
  | none =>
    let (selected, records) := search data checker length start hi #[edge] 24
    return ⟨seed, precisions, selected, records⟩

theorem selectGreedy_sound {data : FaceData} {length : ℚ} {choice : GreedyChoice data length}
    (_success : selectGreedy data length = .ok choice) :
    Multidimensional.RusanovFaceEntropy (FV.Contracts.Blocks.euler2DDomain data.gamma)
      (Multidimensional.physicalEulerEntropy data.gamma)
      (Mesh2D.Euler.physical data.gamma (castArea data.normal))
      (Multidimensional.eulerEntropyFlux data.gamma (castArea data.normal)) choice.selected.effectiveSpeed
        (castState data.left) (castState data.right) ∧
      choice.selected.evidence.bounds.Encloses data.gamma (castArea data.normal)
        choice.selected.effectiveSpeed (castState data.left) (castState data.right) :=
  CheckedCoefficient.sound choice.selected

end CFDLean.Exec.FV.Contracts.EulerFace
