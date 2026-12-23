import CFDLean.Exec.FV.Contracts.EulerHO.NativeFaceBlend
import CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBlendCheck
import CaseFile.Sha256

/-! Inspect the signed entropy of the complete tentative incident update. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Lean EulerBoundary E1.Interval
open Mesh2D (Area Values)

private abbrev ExactState := CartesianEuler.State ℚ

structure ReconstructionEntropyFace (q : Nat) where
  low : Values ReconstructionEntropyNode q
  high : Values ReconstructionEntropyNode q
  lowTransfer : ExactState
  highTransfer : ExactState
  anchor : ExactState
  area : Area ℚ
  firstRegimeMismatch : Option Nat

private def allDirect {q : Nat} (nodes : Values ReconstructionEntropyNode q) : Bool :=
  nodes.toArray.all ReconstructionEntropyNode.isDirect

def ReconstructionEntropyFace.entropy {q : Nat} (face : ReconstructionEntropyFace q)
    (gamma : ℚ) (p : Nat) (factor : ℚ) (applied : ExactState) : Eval p :=
  let terms := epoLogTerms p
  if (factor == 0 && allDirect face.low) || (factor == 1 && allDirect face.high) ||
      (allDirect face.low && allDirect face.high) then
    reconstructionDirectCharge p terms gamma face.area face.anchor applied
  else
    interpolateEntropyFlux factor
      (reconstructionPairedFlux p terms gamma face.area face.anchor face.lowTransfer face.low)
      (reconstructionPairedFlux p terms gamma face.area face.anchor face.highTransfer face.high)

def ReconstructionEntropyFace.zeroAt {q : Nat} (face : ReconstructionEntropyFace q)
    (gamma factor : ℚ) (applied : ExactState) : Bool :=
  let zero := fun nodes : Values ReconstructionEntropyNode q =>
    nodes.toArray.all (ReconstructionEntropyNode.zeroEntropy gamma face.anchor)
  if (factor == 0 && allDirect face.low) || (factor == 1 && allDirect face.high) ||
      (allDirect face.low && allDirect face.high) then
    zeroDirect gamma face.area face.anchor applied
  else if factor == 0 then zero face.low
  else if factor == 1 then zero face.high
  else (allDirect face.low == allDirect face.high) && zero face.low && zero face.high

noncomputable def ReconstructionEntropyFace.value {q : Nat} (face : ReconstructionEntropyFace q)
    (gamma factor : ℚ) (applied : ExactState) : ℝ :=
  if (factor == 0 && allDirect face.low) || (factor == 1 && allDirect face.high) ||
      (allDirect face.low && allDirect face.high) then
    boundaryEntropy gamma (EulerFace.castArea face.area) (EulerFace.castState face.anchor.get)
      (EulerFace.castState applied.get)
  else
    (1-(factor : ℝ)) * reconstructionPairedValue gamma face.area face.anchor face.lowTransfer face.low +
      (factor : ℝ) * reconstructionPairedValue gamma face.area face.anchor face.highTransfer face.high

theorem ReconstructionEntropyFace.entropy_sound {q : Nat} (face : ReconstructionEntropyFace q)
    (gamma : ℚ) (p : Nat) (factor : ℚ) (applied : ExactState)
    (valid : admissibleQ gamma face.anchor.get = true) :
    (face.entropy gamma p factor applied).Fits (face.value gamma factor applied) := by
  unfold ReconstructionEntropyFace.entropy ReconstructionEntropyFace.value
  dsimp only
  split
  · exact reconstructionDirectCharge_sound p (epoLogTerms p) gamma face.area face.anchor applied valid
  · exact interpolateEntropyFlux_sound factor
      (reconstructionPairedFlux_sound p (epoLogTerms p) gamma face.area face.anchor face.lowTransfer face.low valid)
      (reconstructionPairedFlux_sound p (epoLogTerms p) gamma face.area face.anchor face.highTransfer face.high valid)

theorem ReconstructionEntropyFace.zeroAt_sound {q : Nat} (face : ReconstructionEntropyFace q)
    (gamma factor : ℚ) (applied : ExactState)
    (zero : face.zeroAt gamma factor applied = true) :
    face.value gamma factor applied = 0 := by
  by_cases f0 : factor = 0
  · subst factor
    by_cases direct : allDirect face.low = true
    · simp [ReconstructionEntropyFace.zeroAt, ReconstructionEntropyFace.value, direct] at zero ⊢
      exact zeroDirect_sound gamma face.area face.anchor applied zero
    · simp [ReconstructionEntropyFace.zeroAt, ReconstructionEntropyFace.value, direct] at zero ⊢
      exact reconstructionPairedValue_zero gamma face.area face.anchor face.lowTransfer face.low
        (by simpa using zero) (fun yes => False.elim (direct yes))
  · by_cases f1 : factor = 1
    · subst factor
      by_cases direct : allDirect face.high = true
      · simp [ReconstructionEntropyFace.zeroAt, ReconstructionEntropyFace.value, direct] at zero ⊢
        exact zeroDirect_sound gamma face.area face.anchor applied zero
      · simp [ReconstructionEntropyFace.zeroAt, ReconstructionEntropyFace.value, direct] at zero ⊢
        exact reconstructionPairedValue_zero gamma face.area face.anchor face.highTransfer face.high
          (by simpa using zero) (fun yes => False.elim (direct yes))
    · by_cases direct : allDirect face.low = true
      · by_cases right : allDirect face.high = true
        · simp [ReconstructionEntropyFace.zeroAt, ReconstructionEntropyFace.value,
            direct, right] at zero ⊢
          exact zeroDirect_sound gamma face.area face.anchor applied zero
        · simp [ReconstructionEntropyFace.zeroAt, f0, f1, direct, right] at zero
      · by_cases right : allDirect face.high = true
        · simp [ReconstructionEntropyFace.zeroAt, f0, f1, direct, right] at zero
        · simp [ReconstructionEntropyFace.zeroAt, ReconstructionEntropyFace.value,
            f0, f1, direct, right] at zero ⊢
          rw [reconstructionPairedValue_zero gamma face.area face.anchor face.lowTransfer face.low
                (by simpa using zero.1) (fun yes => False.elim (direct yes)),
              reconstructionPairedValue_zero gamma face.area face.anchor face.highTransfer face.high
                (by simpa using zero.2) (fun yes => False.elim (right yes))]
          ring

private def nodeMultiplier (mean : ExactState) : ReconstructionEntropyNode → Option ℚ
  | .paired node => node.constantMultiplier mean
  | .direct .. => none

private theorem nodeMultiplier_sound (gamma : ℚ) (mean anchor : ExactState)
    (node : ReconstructionEntropyNode) (coefficient : ℚ)
    (checked : nodeMultiplier mean node = some coefficient) :
    node.value gamma anchor = (coefficient : ℝ) *
      Multidimensional.physicalEulerEntropy gamma (EulerFace.castState mean.get) := by
  cases node with
  | direct => simp [nodeMultiplier] at checked
  | paired node => exact node.constantMultiplier_sound gamma mean coefficient checked

private def pairedMultiplier {q : Nat} (mean : ExactState)
    (nodes : Values ReconstructionEntropyNode q) : Option ℚ :=
  if allDirect nodes then none else entropyMultiplierSum (nodeMultiplier mean) nodes.toArray.toList

private theorem pairedMultiplier_sound {q : Nat} (gamma : ℚ) (mean anchor transfer : ExactState)
    (area : Area ℚ) (nodes : Values ReconstructionEntropyNode q) (coefficient : ℚ)
    (checked : pairedMultiplier mean nodes = some coefficient) :
    reconstructionPairedValue gamma area anchor transfer nodes = (coefficient : ℝ) *
      Multidimensional.physicalEulerEntropy gamma (EulerFace.castState mean.get) := by
  unfold pairedMultiplier at checked
  split at checked
  · cases checked
  · unfold reconstructionPairedValue
    rw [show nodes.toArray.all ReconstructionEntropyNode.isDirect = false from Bool.eq_false_iff.mpr ‹_›]
    simp only [Bool.false_eq_true, ite_false]
    rw [← Array.foldl_toList]
    exact entropyMultiplierSum_sound (nodeMultiplier mean) (·.value gamma anchor) _
      (nodeMultiplier_sound gamma mean anchor) nodes.toArray.toList coefficient checked

private def ReconstructionEntropyFace.entropyMultiplier {q : Nat} (face : ReconstructionEntropyFace q)
    (gamma factor : ℚ) (mean applied : ExactState) : Option ℚ :=
  if face.zeroAt gamma factor applied then some 0
  else if factor == 0 then pairedMultiplier mean face.low
  else if factor == 1 then pairedMultiplier mean face.high
  else none

private theorem ReconstructionEntropyFace.entropyMultiplier_sound {q : Nat} (face : ReconstructionEntropyFace q)
    (gamma factor : ℚ) (mean applied : ExactState) (coefficient : ℚ)
    (checked : face.entropyMultiplier gamma factor mean applied = some coefficient) :
    face.value gamma factor applied = (coefficient : ℝ) *
      Multidimensional.physicalEulerEntropy gamma (EulerFace.castState mean.get) := by
  unfold ReconstructionEntropyFace.entropyMultiplier at checked
  split at checked
  · rw [← Option.some.inj checked, face.zeroAt_sound gamma factor applied ‹_›]
    simp
  · split at checked
    · have f₀ : factor = 0 := beq_iff_eq.mp ‹_›
      have low : allDirect face.low = false := by
        cases h : allDirect face.low
        · rfl
        · simp [pairedMultiplier, h] at checked
      simp only [ReconstructionEntropyFace.value, f₀, low, Rat.cast_zero, sub_zero, one_mul, zero_mul,
        add_zero, beq_self_eq_true, Bool.and_false, Bool.false_and, Bool.false_or]
      exact pairedMultiplier_sound gamma mean face.anchor face.lowTransfer face.area face.low _ checked
    · split at checked
      · have f₁ : factor = 1 := beq_iff_eq.mp ‹_›
        have high : allDirect face.high = false := by
          cases h : allDirect face.high
          · rfl
          · simp [pairedMultiplier, h] at checked
        simp only [ReconstructionEntropyFace.value, f₁, high, Rat.cast_one, sub_self, zero_mul, one_mul,
          zero_add, Bool.and_false, Bool.or_false]
        exact pairedMultiplier_sound gamma mean face.anchor face.highTransfer face.area face.high _ checked
      · cases checked

structure ReconstructionTrialData (c : PhysicalConfig) (q n : Nat) where
  base : LocalBlendBase c
  high : BlendTransfers c Float
  interior : Values (ReconstructionEntropyFace q) c.mesh.inside
  exterior : Values (ReconstructionEntropyFace q) c.mesh.outside
  input : Values (ReconstructionBudgetInput n) c.mesh.cells

def ReconstructionTrialData.face {c : PhysicalConfig} {q n : Nat}
    (data : ReconstructionTrialData c q n) : BlendFace c → ReconstructionEntropyFace q
  | .inl id => data.interior[id]
  | .inr id => data.exterior[id]

def ReconstructionTrialData.validateAnchors {c : PhysicalConfig} {q n : Nat}
    (data : ReconstructionTrialData c q n) : Bool :=
  data.interior.toArray.all (fun f => admissibleQ c.gammaExact f.anchor.get) &&
    data.exterior.toArray.all (fun f => admissibleQ c.gammaExact f.anchor.get)

private theorem ReconstructionTrialData.validateAnchors_sound {c : PhysicalConfig} {q n : Nat}
    (data : ReconstructionTrialData c q n) (checked : data.validateAnchors = true)
    (face : BlendFace c) : admissibleQ c.gammaExact (data.face face).anchor.get = true := by
  simp only [ReconstructionTrialData.validateAnchors, Bool.and_eq_true, Array.all_eq_true] at checked
  cases face with
  | inl f => exact checked.1 f.val (by simp)
  | inr f => exact checked.2 f.val (by simp)

def ReconstructionTrialData.transfer {c : PhysicalConfig} {q n : Nat}
    (data : ReconstructionTrialData c q n) (factors : FaceFactors c.mesh.inside c.mesh.outside)
    (face : BlendFace c) : NativeState :=
  match face with
  | .inl f => mixedTransfer (factors.get face) data.base.low.inside[f] data.high.inside[f]
  | .inr f => mixedTransfer (factors.get face) data.base.low.outside[f] data.high.outside[f]

private def ReconstructionTrialData.incidentMultiplier {c : PhysicalConfig} {q n : Nat}
    (data : ReconstructionTrialData c q n) (factors : FaceFactors c.mesh.inside c.mesh.outside)
    (mean : ExactState) (incident : BlendFace c × Bool × ExactState) : Option ℚ :=
  let (face, incoming, applied) := incident
  ((data.face face).entropyMultiplier c.gammaExact (factors.get face) mean applied).map
    (fun coefficient => if incoming then -coefficient else coefficient)

private def ReconstructionTrialData.zeroOutgoing {c : PhysicalConfig} {q n : Nat}
    (data : ReconstructionTrialData c q n) (factors : FaceFactors c.mesh.inside c.mesh.outside)
    (mean : ExactState) (incident : Array (BlendFace c × Bool × ExactState)) : Bool :=
  entropyMultiplierSum (data.incidentMultiplier factors mean) incident.toList == some 0

private theorem ReconstructionTrialData.zeroOutgoing_sound {c : PhysicalConfig} {q n : Nat}
    (data : ReconstructionTrialData c q n) (factors : FaceFactors c.mesh.inside c.mesh.outside)
    (mean : ExactState) (incident : Array (BlendFace c × Bool × ExactState))
    (checked : data.zeroOutgoing factors mean incident = true) :
    incident.foldl (fun (sum : ℝ) (face, incoming, applied) =>
      let charge := (data.face face).value c.gammaExact (factors.get face) applied
      if incoming then sum - charge else sum + charge) 0 = 0 := by
  let value : BlendFace c × Bool × ExactState → ℝ := fun (face, incoming, applied) =>
    let charge := (data.face face).value c.gammaExact (factors.get face) applied
    if incoming then -charge else charge
  have item (row : BlendFace c × Bool × ExactState) (a : ℚ)
      (good : data.incidentMultiplier factors mean row = some a) :
      value row = (a : ℝ) * Multidimensional.physicalEulerEntropy c.gammaExact (EulerFace.castState mean.get) := by
    rcases row with ⟨face, incoming, applied⟩
    unfold ReconstructionTrialData.incidentMultiplier at good
    dsimp only at good
    cases hm : (data.face face).entropyMultiplier c.gammaExact (factors.get face) mean applied with
    | none => simp [hm] at good
    | some multiplier =>
      have equal : (if incoming then -multiplier else multiplier) = a := by
        simpa [hm] using good
      have semantic := (data.face face).entropyMultiplier_sound c.gammaExact
        (factors.get face) mean applied multiplier hm
      cases incoming <;> simp [value, ← equal, semantic, neg_mul]
  have zero : entropyMultiplierSum (data.incidentMultiplier factors mean) incident.toList = some 0 :=
    beq_iff_eq.mp checked
  have result := entropyMultiplierSum_sound (data.incidentMultiplier factors mean) value _
    item incident.toList 0 zero
  have step (sum : ℝ) (row : BlendFace c × Bool × ExactState) :
      (let (face, incoming, applied) := row
        let charge := (data.face face).value c.gammaExact (factors.get face) applied
        if incoming then sum - charge else sum + charge) = sum + value row := by
    rcases row with ⟨face, incoming, applied⟩
    cases incoming <;> simp [value, sub_eq_add_neg]
  simp_rw [step]
  rw [← Array.foldl_toList, result]
  simp

def ReconstructionTrialData.checkCell {c : PhysicalConfig} {q n : Nat}
    (data : ReconstructionTrialData c q n) (factors : FaceFactors c.mesh.inside c.mesh.outside)
    (input : ReconstructionBudgetInput n) (cell : Fin c.mesh.cells) :
    Except FaceFailure ReconstructionCellCheck :=
  checkReconstructionBlendCell data.base input (data.transfer factors)
    (fun p f applied => (data.face f).entropy c.gammaExact p (factors.get f) applied)
    (data.zeroOutgoing factors) cell

def ReconstructionTrialData.checkCellRecorded {c : PhysicalConfig} {q n : Nat}
    (data : ReconstructionTrialData c q n) (factors : FaceFactors c.mesh.inside c.mesh.outside)
    (input : ReconstructionBudgetInput n) (cell : Fin c.mesh.cells) :
    Except FaceFailure (ReconstructionCellCheck × Option (Array NativeState)) :=
  checkReconstructionBlendCellRecorded data.base input (data.transfer factors)
    (fun p f applied => (data.face f).entropy c.gammaExact p (factors.get f) applied)
    (data.zeroOutgoing factors) cell

theorem ReconstructionTrialData.checkCell_sound {c : PhysicalConfig} {q n : Nat} (data : ReconstructionTrialData c q n)
    (factors : FaceFactors c.mesh.inside c.mesh.outside)
    (input : ReconstructionBudgetInput n) (cell : Fin c.mesh.cells)
    (validated : input.validate c.gammaExact = .ok ())
    (anchors : data.validateAnchors = true)
    (decoded : Mesh2D.Euler.State ℚ) (incident : Array (BlendFace c × Bool × CartesianEuler.State ℚ))
    (updateDecoded : exactState (localBlendState data.base (data.transfer factors) cell) = .ok decoded)
    (incidencesDecoded : data.base.rows[cell].mapM (fun (face, incoming) => do
      let value ← CartesianEuler.pack <$> exactState (data.transfer factors face)
      return (face, incoming, value)) = .ok incident)
    (receipt : ReconstructionCellCheck) (successful : data.checkCell factors input cell = .ok receipt)
    (accepted : receipt.reason = none) :
    let transfer := fun f t => (data.face f).value c.gammaExact (factors.get f) t
    let outgoing := incident.foldl (fun (sum : ℝ) (face, incoming, state) =>
      if incoming then sum - transfer face state else sum + transfer face state) 0
    let residue := Multidimensional.physicalEulerEntropy c.gammaExact (EulerFace.castState decoded) -
      Multidimensional.physicalEulerEntropy c.gammaExact (EulerFace.castState input.mean.get) +
        ((data.base.step / c.mesh.exact.volume[cell] : ℚ) : ℝ) * outgoing
    let budget := reconstructionAllowance c.gammaExact (EulerFace.castState input.mean.get)
      (fun j : Fin n => (input.weights[j] : ℝ)) (fun j => EulerFace.castState input.samples[j].get)
    EulerFace.castState decoded ∈ Blocks.euler2DDomain (c.gammaExact : ℝ) ∧ 0 ≤ budget ∧ residue ≤ budget := by
  dsimp only
  rcases input.validate_sound c.gammaExact validated with ⟨positive, normalized, mean, samples⟩
  have gas : (1 : ℝ) < (c.gammaExact : ℝ) := by
    have rationalGas : (1 : ℚ) < c.gammaExact := by
      simp [admissibleQ] at mean
      exact mean.1.1
    exact_mod_cast rationalGas
  let estimate := fun p f t => (data.face f).entropy c.gammaExact p (factors.get f) t
  let zero := data.zeroOutgoing factors
  let transfer := fun f t => (data.face f).value c.gammaExact (factors.get f) t
  have ready : checkReconstructionBlendCell data.base input (data.transfer factors)
      estimate zero cell = .ok receipt := successful
  refine ⟨checkReconstructionBlendCell_admissible data.base input _ estimate zero cell decoded updateDecoded receipt ready accepted, ?_, ?_⟩
  · exact reconstructionAllowance_nonneg gas (admissibleQ_real mean)
      (fun j => admissibleQ_real (samples j)) (fun j => by exact_mod_cast (positive j).le)
  · exact checkReconstructionBlendCell_sound data.base input _ estimate zero transfer cell decoded
      incident updateDecoded incidencesDecoded normalized
      (fun p f t => (data.face f).entropy_sound c.gammaExact p (factors.get f) t (data.validateAnchors_sound anchors f))
      (data.zeroOutgoing_sound factors)
      receipt ready accepted

private theorem foldListOn {α β : Type} (entries : List α) (left right : β → α → β)
    (base : β) (same : ∀ entry ∈ entries, ∀ b, left b entry = right b entry) :
    entries.foldl left base = entries.foldl right base := by
  induction entries generalizing base with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.foldl_cons]
    rw [same entry (by simp)]
    exact ih _ (fun x hx => same x (by simp [hx]))

/-- Faces outside the ordered incidence row cannot alter this updated state
or the entropy charge of any of its incident faces. -/
theorem ReconstructionTrialData.zeroIncidentOperators {c : PhysicalConfig} {q n : Nat}
    (data : ReconstructionTrialData c q n) (factors : FaceFactors c.mesh.inside c.mesh.outside)
    (cell : Fin c.mesh.cells)
    (zeros : ∀ entry ∈ data.base.rows[cell].toList, factors.get entry.1 = 0) :
    let low := FaceFactors.uniform c.mesh.inside c.mesh.outside 0
    localBlendState data.base (data.transfer factors) cell =
      localBlendState data.base (data.transfer low) cell ∧
    ∀ entry ∈ data.base.rows[cell].toList, ∀ state,
      (data.face entry.1).value c.gammaExact (factors.get entry.1) state =
        (data.face entry.1).value c.gammaExact (low.get entry.1) state := by
  dsimp only
  have uniform (face : BlendFace c) : (FaceFactors.uniform c.mesh.inside c.mesh.outside 0).get face = 0 := by
    cases face <;> simp [FaceFactors.get, FaceFactors.uniform]
  have transfer (entry) (mem : entry ∈ data.base.rows[cell].toList) :
      data.transfer factors entry.1 = data.transfer (FaceFactors.uniform c.mesh.inside c.mesh.outside 0) entry.1 := by
    have equality := (zeros entry mem).trans (uniform entry.1).symm
    rcases entry with ⟨face, incoming⟩
    cases face <;> simp only [ReconstructionTrialData.transfer] <;> rw [equality]
  constructor
  · let model := CartesianEuler.model c.gamma Float.abs Float.sqrt max (admissibleFloat c.gamma)
    let low := FaceFactors.uniform c.mesh.inside c.mesh.outside 0
    have sameFlow :
        sumBlendRow model.add model.sub model.zero (data.transfer factors) data.base.rows[cell] =
        sumBlendRow model.add model.sub model.zero (data.transfer low) data.base.rows[cell] := by
      unfold sumBlendRow
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      apply foldListOn
      intro entry mem state
      rcases entry with ⟨face, incoming⟩
      simp only [transfer (face, incoming) mem, low]
    unfold localBlendState
    dsimp only
    rw [sameFlow]
  · intro entry mem state
    rw [zeros entry mem, uniform]

/-- With the same already admissible update and signed charge, a passed
constant check and nonnegative original allowance exclude a strict residual. -/
theorem reconstructionConstantAccepted_notPositive {N : Type} [Fintype N]
    (gamma : ℝ) (mean : Fin 4 → ℝ) (weight : N → ℝ) (samples : N → Fin 4 → ℝ)
    (residue otherResidue : ℝ) (hg : 1 < gamma)
    (meanAdmitted : mean ∈ Blocks.euler2DDomain gamma)
    (samplesAdmitted : ∀ j, samples j ∈ Blocks.euler2DDomain gamma)
    (weightsNonnegative : ∀ j, 0 ≤ weight j)
    (constantAccepted : residue ≤ reconstructionAllowance gamma mean weight (fun _ => mean))
    (same : otherResidue = residue) :
    ¬ 0 < otherResidue - reconstructionAllowance gamma mean weight samples := by
  rw [reconstructionAllowance_constant] at constantAccepted
  have nonneg := reconstructionAllowance_nonneg hg meanAdmitted samplesAdmitted weightsNonnegative
  rw [same]
  exact not_lt.mpr (sub_nonpos.mpr (constantAccepted.trans nonneg))

private def factorWords {ni nb : Nat} (factors : FaceFactors ni nb) : Array String :=
  (factors.interior.toArray ++ factors.boundary.toArray).map rationalString

private def factorDigest {ni nb : Nat} (factors : FaceFactors ni nb) : String :=
  CaseFile.Sha256.hash (toJson (factorWords factors)).compress.toUTF8

private def cellRow (label cell : Nat) (row : ReconstructionCellCheck) : Json :=
  let witness := if row.reason == some "inadmissible-blended-update" then "admissibility-refusal"
    else if row.reason == some "interval-inconclusive-entropy-budget" then "interval-inconclusive"
    else if row.identity.isSome then "exact-identity" else "outward-interval"
  Json.mkObj [("cell", toJson cell), ("stage_label", toJson label),
    ("density", toJson (rationalString row.density)), ("pressure", toJson (rationalString row.pressure)),
    ("allowance", blendIntervalJson row.precision row.budget (row.identity.map fun _ => "constant-reconstruction")),
    ("unbudgeted_residual", blendIntervalJson row.precision row.unbudgeted row.identity),
    ("budget_residual", blendIntervalJson row.precision row.residual row.identity),
    ("witness", Json.mkObj [("kind", toJson witness), ("precision_bits", toJson row.precision),
      ("identity_id", toJson row.identity)]), ("reason", toJson row.reason)]

private def reconstructionNodeJson : ReconstructionEntropyNode → Json
  | .paired node => (meanEntropyNodeJson node).setObjVal! "kind" "paired"
  | .direct (a, b) weight transfer => Json.mkObj [
    ("kind", "direct"), ("area", toJson #[rationalString a, rationalString b]),
    ("weight", toJson (rationalString weight)), ("transfer", exactValues transfer)]

def withReconstructionCellRefusal {c : PhysicalConfig} {q n : Nat}
    (data : ReconstructionTrialData c q n) (factors : FaceFactors c.mesh.inside c.mesh.outside)
    (input : ReconstructionBudgetInput n) (sampleWords : Array NativeState)
    (site : MeanBudgetSite) (label : Nat) (time : Float) (cell : Fin c.mesh.cells)
    (row : ReconstructionCellCheck) (appliedWords : Option (Array NativeState)) (problem : FaceFailure) : FaceFailure := Id.run do
  let fields := [("cell", toJson cell.val), ("dimension", toJson c.dimension),
    ("comparison", cellRow label cell.val row), ("output_words", toJson (nativeWords row.output))]
  let mut payload := Json.mkObj fields
  if let some applied := appliedWords then
    let incidences := data.base.rows[cell].zip applied |>.map fun ((face, incoming), transfer) =>
      let charge := data.face face
      let (a, b) := charge.area
      let location := match face with
        | .inl f => [("kind", "interior"), ("face", toJson f.val),
            ("owner", toJson c.mesh.exact.interior[f].owner.val),
            ("neighbor", toJson c.mesh.exact.interior[f].neighbor.val)]
        | .inr f => [("kind", "boundary"), ("face", toJson f.val),
            ("owner", toJson c.mesh.exact.boundary[f].1.val), ("patch", toJson (c.patch f).name)]
      Json.mkObj (location ++ [
        ("incoming", toJson incoming), ("factor", toJson (rationalString (factors.get face))),
        ("area", toJson #[rationalString a, rationalString b]), ("anchor", exactValues charge.anchor),
        ("applied_transfer_words", toJson (nativeWords transfer)), ("low_transfer", exactValues charge.lowTransfer),
        ("high_transfer", exactValues charge.highTransfer),
        ("low_nodes", .arr (charge.low.toArray.map reconstructionNodeJson)),
        ("high_nodes", .arr (charge.high.toArray.map reconstructionNodeJson))])
    let decision := if row.reason == some "entropy-budget-exceeded" then "positive"
      else if row.residual.isSome then "interval-touches-zero-at-cap" else "evaluation-error-at-cap"
    payload := Json.mkObj (fields ++ [
      ("gamma", toJson (rationalString c.gammaExact)), ("dt_word", toJson (CaseFile.word data.base.dt)),
      ("native_volume_word", toJson (CaseFile.word c.mesh.native.volume[cell])),
      ("exact_volume", toJson (rationalString c.mesh.exact.volume[cell])),
      ("input_words", toJson (nativeWords data.base.input[cell])),
      ("sample_words", toJson (sampleWords.map nativeWords)),
      ("sample_weights", toJson (input.weights.toArray.map rationalString)),
      ("factors", toJson (factorWords factors)), ("factors_sha256", toJson (factorDigest factors)),
      ("inside_count", toJson c.mesh.inside), ("incidences", .arr incidences),
      ("decision", toJson decision)])
  let timed := problem.atTime time
  return { timed with evidence := { timed.evidence with meanBudget := some ⟨site, payload⟩ } }

private def comparatorReceipt {ni nb : Nat} (label : Nat) (factors : FaceFactors ni nb)
    (kind : String) (rows representative location : Json) : Json :=
  let digest := if rows == .null then .null else toJson (CaseFile.Sha256.hash rows.compress.toUTF8)
  Json.mkObj [("kind", toJson kind), ("label", toJson label), ("factors_sha256", toJson (factorDigest factors)),
    ("cells_sha256", digest), ("representative", representative), ("location", location)]

private def inspectedCells {c : PhysicalConfig} (face : Option (BlendFace c)) : List (Fin c.mesh.cells) :=
  match face with
  | none => List.finRange c.mesh.cells
  | some (.inr f) => [c.mesh.native.boundary[f].1]
  | some (.inl f) =>
    let record := c.mesh.native.interior[f]
    if record.owner.val < record.neighbor.val then [record.owner, record.neighbor]
    else [record.neighbor, record.owner]

private def checkRegime {c : PhysicalConfig} {q n : Nat} (data : ReconstructionTrialData c q n)
    (factors : FaceFactors c.mesh.inside c.mesh.outside) (face : Option (BlendFace c)) :
    Option (Fin c.mesh.outside × Nat) :=
  let candidates := match face with
    | none => List.finRange c.mesh.outside
    | some (.inl _) => []
    | some (.inr f) => [f]
  candidates.findSome? fun f =>
    let factor := factors.get (.inr f)
    if 0 < factor && factor < 1 then data.exterior[f].firstRegimeMismatch.map (f, ·)
    else none

def checkReconstructionTrial {c : PhysicalConfig} {q n : Nat} (data : ReconstructionTrialData c q n)
    (factors : FaceFactors c.mesh.inside c.mesh.outside) (label : Nat)
    (face : Option (BlendFace c)) (time : Float := 0)
    (samples : Option (Fin c.mesh.cells → Array NativeState) := none) :
    Except FaceFailure (Except FaceFailure (Array (Fin c.mesh.cells × ReconstructionCellCheck)) × Json) := do
  if let some (f, j) := checkRegime data factors face then
    let location := Json.mkObj [("face", toJson f.val), ("node", toJson j), ("patch", toJson (c.patch f).name)]
    return (.error { reason := "illegal-fractional-regime" },
      comparatorReceipt label factors "regime-refused" .null .null location)
  let mut checked := #[]
  let mut representative : Option (Fin c.mesh.cells × ReconstructionCellCheck) := none
  let mut firstFailure := none
  for i in inspectedCells (c := c) face do
    let (row, appliedWords) ← if samples.isSome then data.checkCellRecorded factors data.input[i] i
      else (data.checkCell factors data.input[i] i).map (·, none)
    checked := checked.push (i, row)
    let upper := fun (row : ReconstructionCellCheck) => row.residual.map (·.hi)
    if let some reason := row.reason then
      representative := some (i, row)
      let problem : FaceFailure := { reason, cell := some i.val }
      firstFailure := some (samples.elim problem fun nodes =>
        withReconstructionCellRefusal data factors data.input[i] (nodes i)
          .reconstructionSelected label time i row appliedWords problem)
      break
    if representative.all (fun (_, best) =>
        match upper best, upper row with
        | some a, some b => a < b
        | none, some _ => true
        | _, none => false) then
      representative := some (i, row)
  let some (id, best) := representative | throw { reason := "empty-reconstruction-trial" }
  let rows := .arr (checked.map fun (i, row) => cellRow label i.val row)
  let location := Json.mkObj [("cell", toJson id.val)]
  return ((firstFailure.elim (.ok checked) .error),
    comparatorReceipt label factors "cells-checked" rows (cellRow label id.val best) location)

end CFDLean.Exec.FV.Contracts.EulerHO
