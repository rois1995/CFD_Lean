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

structure CheckedCoefficientRefusal where
  word : Float
  reason : FaceRefusal
  precisions : List Nat := []

private def checkCoefficientEvidenceUsing (data : FaceData) (checker : PreparedNativeFace data)
    (length : ℚ) (coefficient : Float) :
    Except CheckedCoefficientRefusal (CheckedCoefficient data length) :=
  if hl : 0 < length then
    match decoded : E1.value coefficient with
    | none => .error { word := coefficient, reason := .interval .nonfinite }
    | some q =>
      if hq : 0 < q then
        let s := q / length
        let report := checker.evaluate s
        match h : report.result with
        | .ok proof => .ok ⟨coefficient, s, proof, report.precisions, div_pos hq hl, ⟨q, decoded, rfl⟩, by simpa only [report, checker.agrees] using h⟩
        | .error reason => .error ⟨coefficient, reason, report.precisions⟩
      else .error { word := coefficient, reason := .nonpositiveRate }
  else .error { word := coefficient, reason := .interval .invalidParameters }

private def checkCoefficientUsing (data : FaceData) (checker : PreparedNativeFace data)
    (length : ℚ) (coefficient : Float) :
    Except FaceRefusal (CheckedCoefficient data length) :=
  (checkCoefficientEvidenceUsing data checker length coefficient).mapError (·.reason)

def checkCoefficientEvidence (data : FaceData) (length : ℚ) (coefficient : Float) :
    Except CheckedCoefficientRefusal (CheckedCoefficient data length) :=
  checkCoefficientEvidenceUsing data
    ⟨fun a => checkNativeFace {data with speed := a}, fun _ => rfl⟩ length coefficient

def checkCoefficient (data : FaceData) (length : ℚ) (coefficient : Float) :
    Except FaceRefusal (CheckedCoefficient data length) :=
  (checkCoefficientEvidence data length coefficient).mapError (·.reason)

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

structure ProbeHint where
  coefficient : Option UInt64
  outcome : ProbeOutcome
  deriving DecidableEq

instance : Inhabited ProbeHint := ⟨⟨none, .rounding⟩⟩

private def probeError : FaceRefusal → ProbeOutcome
  | .ambiguousAdmissibility | .ambiguousDefect _ | .interval _ => .inconclusive
  | _ => .refused

private def probe (data : FaceData) (checker : PreparedNativeFace data) (length xi : ℚ) (best : CheckedCoefficient data length) :
    Probe × Option {new : CheckedCoefficient data length // new.effectiveSpeed < best.effectiveSpeed} :=
  match roundUpCoefficient (length / xi) with
  | .error _ => (⟨xi, none, .rounding⟩, none)
  | .ok coefficient =>
    let bits := some coefficient.toBits
    match checkCoefficientUsing data checker length coefficient with
    | .error reason => (⟨xi, bits, probeError reason⟩, none)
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
  | trace

def waveSeed (data : FaceData) (length : ℚ) : Except WaveRefusal (WaveChoice × List Nat) :=
  match selectWaveBound 160 data length with
  | .ok picked => .ok (picked, [160])
  | .error .ambiguousVacuum | .error .pressureBudget =>
    (selectWaveBound 320 data length).map fun picked => (picked, [160, 320])
  | .error error => .error error

inductive GreedySelectionRefusal where
  | wave (reason : WaveRefusal)
  | seed (choice : WaveChoice) (precisions : List Nat) (problem : CheckedCoefficientRefusal)

def selectGreedyEvidenceUsing (data : FaceData) (length : ℚ)
    (seedResult : Except WaveRefusal (WaveChoice × List Nat)) :
    Except GreedySelectionRefusal (GreedyChoice data length) := do
  let (seed, precisions) ← seedResult.mapError .wave
  let checker := prepareNativeFace data
  let start ← (checkCoefficientEvidenceUsing data checker length seed.coefficient).mapError
    (.seed seed precisions)
  let hi := 4 * reciprocal start.effectiveSpeed
  let (edge, candidate) := probe data checker length hi start
  match candidate with
  | some improved => return ⟨seed, precisions, improved.val, #[edge]⟩
  | none =>
    let (selected, records) := search data checker length start hi #[edge] 24
    return ⟨seed, precisions, selected, records⟩

def selectGreedyUsing (data : FaceData) (length : ℚ)
    (seedResult : Except WaveRefusal (WaveChoice × List Nat)) :
    Except GreedyRefusal (GreedyChoice data length) :=
  (selectGreedyEvidenceUsing data length seedResult).mapError fun
    | .wave reason => .wave reason
    | .seed _ _ problem => .seed problem.reason

def selectGreedy (data : FaceData) (length : ℚ) : Except GreedyRefusal (GreedyChoice data length) :=
  selectGreedyUsing data length (waveSeed data length)

/-- The final selected word checks the feasible prefix. A positive defect at the fastest
refused word checks the refused suffix. Inconclusive probes are checked individually. -/
def replayGreedyUsing (data : FaceData) (length : ℚ) (hints : Array ProbeHint)
    (seedResult : Except WaveRefusal (WaveChoice × List Nat)) :
    Except GreedyRefusal (GreedyChoice data length) := do
  unless 0 < hints.size && hints.size ≤ 25 do throw .trace
  let (seed, precisions) ← seedResult.mapError .wave
  let checker := prepareNativeFace data
  let start ← (checkCoefficientUsing data checker length seed.coefficient).mapError .seed
  let mut best := start.effectiveSpeed
  let mut word := start.word
  let mut hi := 4 * reciprocal best
  let mut probes := #[]
  let mut refused : Array (Float × ℚ) := #[]
  for i in [:hints.size] do
    unless reciprocal best < hi do throw .trace
    let xi := if i == 0 then hi else (reciprocal best + hi) / 2
    let hint := hints[i]!
    match roundUpCoefficient (length / xi) with
    | .error _ =>
      unless hint.coefficient.isNone && hint.outcome == .rounding do throw .trace
      hi := xi
    | .ok coefficient =>
      unless hint.coefficient == some coefficient.toBits do throw .trace
      let some q := E1.value coefficient | throw .trace
      let speed := q / length
      if hint.outcome == .feasible then
        unless 0 < speed && speed < best do throw .trace
        best := speed
        word := coefficient
        if i == 0 then
          unless hints.size == 1 do throw .trace
          hi := reciprocal best
      else if hint.outcome == .refused then
        unless 0 < speed do throw .trace
        refused := refused.push (coefficient, speed)
        hi := xi
      else
        let actual := match checkCoefficientUsing data checker length coefficient with
          | .ok checked => if checked.effectiveSpeed < best then .feasible else .noImprovement
          | .error reason => probeError reason
        unless actual == hint.outcome do throw .trace
        hi := xi
    probes := probes.push ⟨xi, hint.coefficient, hint.outcome⟩
  unless hints.size == 25 || hi ≤ reciprocal best do throw .trace
  let chosen ← (checkCoefficientUsing data checker length word).mapError .seed
  if !refused.isEmpty then
    let fastest := refused.foldl (fun saved (_, speed) => max saved speed) 0
    let boundary := {data with speed := fastest}
    unless positiveDefectCheck 160 64 boundary || positiveDefectCheck 320 128 boundary do
      for (coefficient, _) in refused do
        match checkCoefficientUsing data checker length coefficient with
        | .error reason => unless probeError reason == .refused do throw .trace
        | .ok _ => throw .trace
  return ⟨seed, precisions, chosen, probes⟩

def replayGreedy (data : FaceData) (length : ℚ) (hints : Array ProbeHint) :
    Except GreedyRefusal (GreedyChoice data length) :=
  replayGreedyUsing data length hints (waveSeed data length)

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

theorem replayGreedy_prefixChecked {data : FaceData} {length : ℚ} {hints : Array ProbeHint}
    {choice : GreedyChoice data length} (_success : replayGreedy data length hints = .ok choice)
    {a : ℝ} (larger : (choice.selected.effectiveSpeed : ℝ) ≤ a) :
    Multidimensional.RusanovFaceEntropy (FV.Contracts.Blocks.euler2DDomain data.gamma)
      (Multidimensional.physicalEulerEntropy data.gamma)
      (Mesh2D.Euler.physical data.gamma (castArea data.normal))
      (Multidimensional.eulerEntropyFlux data.gamma (castArea data.normal)) a
        (castState data.left) (castState data.right) := by
  have selected : (0 : ℝ) < choice.selected.effectiveSpeed := by exact_mod_cast choice.selected.positive
  obtain ⟨gamma, left, right⟩ :=
    checkNativeFace_admissible {data with speed := choice.selected.effectiveSpeed} choice.selected.checked
  let domain := FV.Contracts.Blocks.euler2DDomain (data.gamma : ℝ)
  let entropy := Multidimensional.physicalEulerEntropy (data.gamma : ℝ)
  let flux := Mesh2D.Euler.physical (data.gamma : ℝ) (castArea data.normal)
  let q := Multidimensional.eulerEntropyFlux (data.gamma : ℝ) (castArea data.normal)
  have checked := (reciprocalFeasible_inv domain entropy flux q choice.selected.effectiveSpeed
    (castState data.left) (castState data.right)).2 choice.selected.sound.1
  have lower : (0 : ℝ) ≤ 1 / a := div_nonneg zero_le_one (selected.le.trans larger)
  have order : 1 / a ≤ 1 / (choice.selected.effectiveSpeed : ℝ) := one_div_le_one_div_of_le selected larger
  exact (reciprocalFeasible_inv domain entropy flux q a (castState data.left) (castState data.right)).1
    (reciprocalFeasible_prefix (Multidimensional.physicalEulerEntropy_convex gamma)
      left right lower order checked)

theorem positiveDefect_slowerRate_refused (p terms : Nat) (data : FaceData)
    (gamma : 1 < (data.gamma : ℝ))
    (hl : castState data.left ∈ FV.Contracts.Blocks.euler2DDomain data.gamma)
    (hr : castState data.right ∈ FV.Contracts.Blocks.euler2DDomain data.gamma)
    (refused : positiveDefectCheck p terms data = true) {a : ℝ} (pos : 0 < a)
    (lower : a ≤ (data.speed : ℝ)) :
    ¬ Multidimensional.RusanovFaceEntropy (FV.Contracts.Blocks.euler2DDomain data.gamma)
      (Multidimensional.physicalEulerEntropy data.gamma)
      (Mesh2D.Euler.physical data.gamma (castArea data.normal))
      (Multidimensional.eulerEntropyFlux data.gamma (castArea data.normal)) a
        (castState data.left) (castState data.right) := by
  let domain := FV.Contracts.Blocks.euler2DDomain (data.gamma : ℝ)
  let entropy := Multidimensional.physicalEulerEntropy (data.gamma : ℝ)
  let flux := Mesh2D.Euler.physical (data.gamma : ℝ) (castArea data.normal)
  let q := Multidimensional.eulerEntropyFlux (data.gamma : ℝ) (castArea data.normal)
  have rejected := fun f => positiveDefectCheck_sound p terms data refused
    ((reciprocalFeasible_inv domain entropy flux q data.speed (castState data.left) (castState data.right)).1 f)
  intro accepted
  exact reciprocalInfeasible_suffix (Multidimensional.physicalEulerEntropy_convex gamma) hl hr
    (div_nonneg zero_le_one (pos.le.trans lower)) (one_div_le_one_div_of_le pos lower) rejected
    ((reciprocalFeasible_inv domain entropy flux q a (castState data.left) (castState data.right)).2 accepted)

end CFDLean.Exec.FV.Contracts.EulerFace
