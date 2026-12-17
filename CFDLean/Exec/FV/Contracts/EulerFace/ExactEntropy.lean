import CFDLean.Exec.FV.Contracts.EulerFace.Entropy
import CFDLean.Exec.E1.Binary64

/-! Exact binary64 input interpretation and the equality cases of the face check. -/

namespace CFDLean.Exec.FV.Contracts.EulerFace

open CFDLean.Exec.E1.Interval Multidimensional
open CartesianEuler (pack unpack_pack)
open Mesh2D (Area)

structure FaceData where
  gamma : ℚ
  normal : Area ℚ
  speed : ℚ
  left : Mesh2D.Euler.State ℚ
  right : Mesh2D.Euler.State ℚ

inductive FaceEvidenceKind where
  | interval | equalStates | contact
  deriving DecidableEq, Repr

structure FaceEvidence where
  bounds : Bounds
  kind : FaceEvidenceKind

def castState (u : Mesh2D.Euler.State ℚ) : RealState := fun k => u k

def castArea (a : Area ℚ) : Area ℝ := (a.1, a.2)

def toIntervals (p : Nat) (u : Mesh2D.Euler.State ℚ) : CartesianEuler.State (Eval p) :=
  pack fun k => constant p (u k)

private theorem toIntervals_fits (p : Nat) (u : Mesh2D.Euler.State ℚ) :
    EulerCartesianFits (toIntervals p u) (pack (castState u)) := by
  intro k
  simp only [toIntervals, unpack_pack, castState]
  exact constant_fits p (u k)

def decodeState (state : Fin 4 → Float) : Except E1.Interval.Failure (Mesh2D.Euler.State ℚ) := do
  let words ← Vector.ofFnM fun k =>
    match E1.value (state k) with
    | some q => .ok q
    | none => .error .nonfinite
  return words.get

private def velocity {α : Type} [Div α] (u : Mesh2D.Euler.State α) : Area α :=
  (u 1 / u 0, u 2 / u 0)

private theorem reconstructContact {γ : ℝ} (hg : 1 < γ) (u : RealState) (hr : 0 < u 0) :
    eulerContact γ (Mesh2D.Euler.pressure γ u) (velocity u) (u 0) = u := by
  funext k
  fin_cases k
  · rfl
  · change u 0 * (u 1 / u 0) = u 1
    field_simp
  · change u 0 * (u 2 / u 0) = u 2
    field_simp
  · change (γ - 1) * (u 3 - (u 1 * u 1 + u 2 * u 2) / (2 * u 0)) / (γ - 1) +
      u 0 / 2 * ((u 1 / u 0) ^ 2 + (u 2 / u 0) ^ 2) = u 3
    field_simp [hr.ne', (sub_ne_zero.mpr hg.ne')]
    ring

private def contactCondition (data : FaceData) : Prop :=
  Mesh2D.Euler.pressure data.gamma data.left = Mesh2D.Euler.pressure data.gamma data.right ∧
  (velocity data.left).1 = (velocity data.right).1 ∧
  (velocity data.left).2 = (velocity data.right).2 ∧
  |(velocity data.left).1 * data.normal.1 + (velocity data.left).2 * data.normal.2| ≤ data.speed

private instance (data : FaceData) : Decidable (contactCondition data) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private def admissibleData (data : FaceData) : Prop :=
  1 < data.gamma ∧ 0 < data.speed ∧ 0 < data.left 0 ∧ 0 < data.right 0 ∧
    0 < Mesh2D.Euler.pressure data.gamma data.left ∧ 0 < Mesh2D.Euler.pressure data.gamma data.right

private instance (data : FaceData) : Decidable (admissibleData data) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

private theorem pressure_cast (g : ℚ) (u : Mesh2D.Euler.State ℚ) :
    ((Mesh2D.Euler.pressure g u : ℚ) : ℝ) = Mesh2D.Euler.pressure (g : ℝ) (castState u) := by
  simp [Mesh2D.Euler.pressure, castState]

private theorem contact_sound (data : FaceData) (valid : admissibleData data)
    (contact : contactCondition data) :
    RusanovFaceEntropy (Blocks.euler2DDomain data.gamma) (physicalEulerEntropy data.gamma)
      (Mesh2D.Euler.physical data.gamma (castArea data.normal))
      (eulerEntropyFlux data.gamma (castArea data.normal)) data.speed
      (castState data.left) (castState data.right) := by
  rcases valid with ⟨hg, ha, hl, hr, hp, _⟩
  rcases contact with ⟨pe, vx, vy, dominates⟩
  have gamma : (1 : ℝ) < data.gamma := by exact_mod_cast hg
  have speed : (0 : ℝ) < data.speed := by exact_mod_cast ha
  have left : 0 < castState data.left 0 := by
    change (0 : ℝ) < (data.left 0 : ℝ)
    exact_mod_cast hl
  have right : 0 < castState data.right 0 := by
    change (0 : ℝ) < (data.right 0 : ℝ)
    exact_mod_cast hr
  have pressurePos : 0 < Mesh2D.Euler.pressure (data.gamma : ℝ) (castState data.left) := by
    rw [← pressure_cast]
    exact_mod_cast hp
  have pressureEq : Mesh2D.Euler.pressure (data.gamma : ℝ) (castState data.left) =
      Mesh2D.Euler.pressure (data.gamma : ℝ) (castState data.right) := by
    rw [← pressure_cast, ← pressure_cast]
    exact_mod_cast pe
  have ve : velocity (castState data.left) = velocity (castState data.right) := by
    apply Prod.ext
    · simpa [velocity, castState] using (congrArg (fun q : ℚ => (q : ℝ)) vx)
    · simpa [velocity, castState] using (congrArg (fun q : ℚ => (q : ℝ)) vy)
  have normalSpeed : |contactNormalVelocity (castArea data.normal) (velocity (castState data.left))| ≤
      (data.speed : ℝ) := by
    have castDominates : ((|(velocity data.left).1 * data.normal.1 +
        (velocity data.left).2 * data.normal.2| : ℚ) : ℝ) ≤ data.speed := Rat.cast_le.mpr dominates
    simpa [contactNormalVelocity, castArea, velocity, castState, Rat.cast_abs] using castDominates
  have validFace := eulerContact_faceEntropy gamma pressurePos left right (castArea data.normal)
    (velocity (castState data.left)) speed normalSpeed
  rw [reconstructContact gamma _ left] at validFace
  have rightState := reconstructContact gamma (castState data.right) right
  rw [← pressureEq, ← ve] at rightState
  rw [rightState] at validFace
  exact validFace

private theorem equalState_bar (g : ℝ) (n : Area ℝ) (a : ℝ) (u : RealState) :
    rusanovBar (Mesh2D.Euler.physical g n) a u u = u := by
  funext k
  simp only [rusanovBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, sub_self,
    Pi.zero_apply, mul_zero, sub_zero]
  ring

private theorem equalState_phi (g : ℝ) (n : Area ℝ) (a : ℝ) (u : RealState) :
    phi g n a u u = 0 := by
  rw [phi, equalState_bar]
  simp only [sub_self, zero_div, add_zero]
  ring

private def uniformBounds (p : Nat) (data : FaceData) : Except FaceRefusal Bounds := do
  let rho ← (round p (data.left 0) (data.left 0)).mapError .interval
  let pressure := Mesh2D.Euler.pressure data.gamma data.left
  let pr ← (round p pressure pressure).mapError .interval
  let zero ← (round p 0 0).mapError .interval
  return ⟨rho, pr, zero⟩

private def contactBounds (p : Nat) (computed : Except FaceRefusal Bounds) :
    Except FaceRefusal Bounds := do
  let enclosure ← computed
  let signed ← (round p enclosure.defect.lo (min 0 enclosure.defect.hi)).mapError .interval
  return { enclosure with defect := signed }

private def checkedContact (p terms : Nat) (data : FaceData) : Except FaceRefusal Bounds :=
  contactBounds p (encloseFace terms (constant p data.gamma)
    (constant p data.normal.1, constant p data.normal.2) (constant p data.speed)
    (toIntervals p data.left) (toIntervals p data.right))

def verifyExactFace (p terms : Nat) (data : FaceData) : Except FaceRefusal FaceEvidence := do
  if admissibleData data then
    if ∀ k, data.left k = data.right k then
      return ⟨← uniformBounds p data, .equalStates⟩
    if contactCondition data then
      return ⟨← checkedContact p terms data, .contact⟩
    let normal := (constant p data.normal.1, constant p data.normal.2)
    return ⟨← verifyFace terms (constant p data.gamma) normal (constant p data.speed)
      (toIntervals p data.left) (toIntervals p data.right), .interval⟩
  else if data.speed ≤ 0 then throw .nonpositiveRate
  else throw .inadmissibleEndpoint

def cacheFaceEndpoints (p terms : Nat) (base : FaceData) : Option (DefectEndpoints p) :=
  if ∀ k, base.left k = base.right k then none
  else some (prepareDefect terms (constant p base.gamma)
    (constant p base.normal.1, constant p base.normal.2) (toIntervals p base.left) (toIntervals p base.right))

def verifyCachedExactFace (p terms : Nat) (base : FaceData) (cached : Option (DefectEndpoints p))
    (a : ℚ) : Except FaceRefusal FaceEvidence :=
  let data := {base with speed := a}
  match cached with
  | none => verifyExactFace p terms data
  | some endpoints =>
    if admissibleData data then
      let box := enclosePreparedFace terms (constant p base.gamma)
        (constant p base.normal.1, constant p base.normal.2) (constant p a)
        (toIntervals p base.left) (toIntervals p base.right) endpoints
      if contactCondition data then
        (contactBounds p box).map fun bounds => ⟨bounds, .contact⟩
      else
        (acceptEnclosure box).map fun bounds => ⟨bounds, .interval⟩
    else if a ≤ 0 then .error .nonpositiveRate
    else .error .inadmissibleEndpoint

theorem verifyCachedExactFace_eq (p terms : Nat) (base : FaceData) (a : ℚ) :
    verifyCachedExactFace p terms base (cacheFaceEndpoints p terms base) a =
      verifyExactFace p terms {base with speed := a} := by
  by_cases same : ∀ k, base.left k = base.right k
  · simp [verifyCachedExactFace, cacheFaceEndpoints, same]
  · simp only [verifyCachedExactFace, cacheFaceEndpoints, same, ↓reduceIte,
      verifyExactFace, checkedContact, verifyFace, encloseFace]
    split
    · split <;> rfl
    · split <;> rfl

private theorem roundedBounds {p : Nat} {lo hi : ℚ} {q : ℝ} {out : E1.Interval.Dyadic}
    (lower : (lo : ℝ) ≤ q) (upper : q ≤ (hi : ℝ))
    (h : (round p lo hi).mapError FaceRefusal.interval = .ok out) : out.Contains q := by
  have enclosure := round_encloses p lower upper
  cases result : round p lo hi with
  | error e => simp [result, Except.mapError] at h
  | ok d =>
    simp only [result, Except.mapError, Except.ok.injEq] at h
    subst out
    simpa [result, Encloses] using enclosure

private theorem uniformBounds_encloses (p : Nat) (data : FaceData)
    (equal : castState data.left = castState data.right) {bounds : Bounds}
    (success : uniformBounds p data = .ok bounds) :
    bounds.Encloses data.gamma (castArea data.normal) data.speed
      (castState data.left) (castState data.right) := by
  obtain ⟨rho, hr, success⟩ := faceBind_ok success
  obtain ⟨pressure, hp, success⟩ := faceBind_ok success
  obtain ⟨signed, hd, success⟩ := faceBind_ok success
  cases success
  rw [← equal, Bounds.Encloses, equalState_bar, equalState_phi, ← pressure_cast]
  exact ⟨roundedBounds le_rfl le_rfl hr, roundedBounds le_rfl le_rfl hp,
    roundedBounds (by norm_num) (by norm_num) hd⟩

private theorem checkedContact_encloses (p terms : Nat) (data : FaceData)
    (valid : admissibleData data) (contact : contactCondition data) {bounds : Bounds}
    (success : checkedContact p terms data = .ok bounds) :
    bounds.Encloses data.gamma (castArea data.normal) data.speed
      (castState data.left) (castState data.right) := by
  obtain ⟨initial, hinitial, success⟩ := faceBind_ok success
  obtain ⟨signed, hsigned, success⟩ := faceBind_ok success
  cases success
  have normalFit : AreaFits (constant p data.normal.1, constant p data.normal.2)
      (castArea data.normal) := ⟨constant_fits p data.normal.1, constant_fits p data.normal.2⟩
  have enclosed := encloseFace_sound terms (constant_fits p data.gamma) normalFit
    (constant_fits p data.speed) (toIntervals_fits p data.left) (toIntervals_fits p data.right) hinitial
  simp only [unpack_pack] at enclosed
  have sign := (faceEntropy_iff data.gamma (castArea data.normal) data.speed
    (castState data.left) (castState data.right)).1 (contact_sound data valid contact)
  have upper := le_min sign.2 enclosed.2.2.2.2.2.2.2
  exact ⟨enclosed.2.2.2.2.1, enclosed.2.2.2.2.2.1,
    roundedBounds enclosed.2.2.2.2.2.2.1 (by simpa only [Rat.cast_min, Rat.cast_zero] using upper) hsigned⟩

theorem verifyExactFace_checked (p terms : Nat) (data : FaceData) {report : FaceEvidence}
    (success : verifyExactFace p terms data = .ok report) :
    RusanovFaceEntropy (Blocks.euler2DDomain data.gamma) (physicalEulerEntropy data.gamma)
      (Mesh2D.Euler.physical data.gamma (castArea data.normal))
      (eulerEntropyFlux data.gamma (castArea data.normal)) data.speed
      (castState data.left) (castState data.right) ∧
    report.bounds.Encloses data.gamma (castArea data.normal) data.speed
      (castState data.left) (castState data.right) := by
  unfold verifyExactFace at success
  split at success
  · rename_i valid
    split at success
    · rename_i equal
      obtain ⟨bounds, checked, h⟩ := faceBind_ok success
      cases h
      have equalReal : castState data.left = castState data.right := by
        funext k
        exact congrArg (fun q : ℚ => (q : ℝ)) (equal k)
      have density : 0 < castState data.left 0 := by
        change (0 : ℝ) < (data.left 0 : ℝ)
        exact_mod_cast valid.2.2.1
      have pressure : 0 < Mesh2D.Euler.pressure (data.gamma : ℝ) (castState data.left) := by
        rw [← pressure_cast]
        exact_mod_cast valid.2.2.2.2.1
      refine ⟨?_, uniformBounds_encloses p data equalReal checked⟩
      rw [← equalReal, faceEntropy_iff, equalState_bar, equalState_phi]
      exact ⟨⟨density, pressure⟩, le_rfl⟩
    · split at success
      · rename_i contact
        obtain ⟨bounds, checked, h⟩ := faceBind_ok success
        cases h
        exact ⟨contact_sound data valid contact, checkedContact_encloses p terms data valid contact checked⟩
      · obtain ⟨bounds, checked, h⟩ := faceBind_ok success
        cases h
        have normalFit : AreaFits (constant p data.normal.1, constant p data.normal.2)
            (castArea data.normal) := ⟨constant_fits p data.normal.1, constant_fits p data.normal.2⟩
        have certified := verifyFace_checked terms (constant_fits p data.gamma)
          normalFit (constant_fits p data.speed) (toIntervals_fits p data.left) (toIntervals_fits p data.right)
          checked
        simp only [unpack_pack] at certified
        exact ⟨certified.1.2, certified.2⟩
  · split at success <;> cases success

theorem verifyExactFace_sound (p terms : Nat) (data : FaceData) {report : FaceEvidence}
    (success : verifyExactFace p terms data = .ok report) :
    RusanovFaceEntropy (Blocks.euler2DDomain data.gamma) (physicalEulerEntropy data.gamma)
      (Mesh2D.Euler.physical data.gamma (castArea data.normal))
      (eulerEntropyFlux data.gamma (castArea data.normal)) data.speed
      (castState data.left) (castState data.right) :=
  (verifyExactFace_checked p terms data success).1

/-- Prefer the dyadic test for nonuniform exact stage states. This avoids
forming their potentially large rational pressure twice. -/
def verifyReferenceFace (p terms : Nat) (data : FaceData) : Except FaceRefusal FaceEvidence := do
  if ∀ k, data.left k = data.right k then return ← verifyExactFace p terms data
  match verifyFace terms (constant p data.gamma)
    (constant p data.normal.1, constant p data.normal.2) (constant p data.speed)
    (toIntervals p data.left) (toIntervals p data.right) with
  | .ok bounds => return ⟨bounds, .interval⟩
  | .error (.ambiguousDefect _) => verifyExactFace p terms data
  | .error reason => throw reason

theorem verifyReferenceFace_sound (p terms : Nat) (data : FaceData) {report : FaceEvidence}
    (success : verifyReferenceFace p terms data = .ok report) :
    RusanovFaceEntropy (Blocks.euler2DDomain data.gamma) (physicalEulerEntropy data.gamma)
      (Mesh2D.Euler.physical data.gamma (castArea data.normal))
      (eulerEntropyFlux data.gamma (castArea data.normal)) data.speed
      (castState data.left) (castState data.right) ∧
    report.bounds.Encloses data.gamma (castArea data.normal) data.speed
      (castState data.left) (castState data.right) := by
  unfold verifyReferenceFace at success
  split at success
  · exact verifyExactFace_checked p terms data success
  · cases h : verifyFace terms (constant p data.gamma)
      (constant p data.normal.1, constant p data.normal.2) (constant p data.speed)
      (toIntervals p data.left) (toIntervals p data.right) with
    | error err =>
      cases err <;> simp only [h] at success <;>
        first | exact verifyExactFace_checked p terms data success | cases success
    | ok bounds =>
      simp only [h, pure, Except.pure, Except.ok.injEq] at success
      subst report
      have normalFit : AreaFits (constant p data.normal.1, constant p data.normal.2)
          (castArea data.normal) := ⟨constant_fits p data.normal.1, constant_fits p data.normal.2⟩
      have verified := verifyFace_checked terms (constant_fits p data.gamma) normalFit
        (constant_fits p data.speed) (toIntervals_fits p data.left) (toIntervals_fits p data.right) h
      simp only [unpack_pack] at verified
      exact ⟨verified.1.2, verified.2⟩

private def boxFaceData (p terms : Nat) (data : FaceData) : Except FaceRefusal Bounds :=
  encloseFace terms (constant p data.gamma) (constant p data.normal.1, constant p data.normal.2)
    (constant p data.speed) (toIntervals p data.left) (toIntervals p data.right)

def positiveDefectCheck (p terms : Nat) (data : FaceData) : Bool :=
  match boxFaceData p terms data with
  | .error _ => false
  | .ok bounds => decide (0 < bounds.defect.lo)

theorem positiveDefectCheck_sound (p terms : Nat) (data : FaceData)
    (proved : positiveDefectCheck p terms data = true) :
    ¬ RusanovFaceEntropy (Blocks.euler2DDomain data.gamma) (physicalEulerEntropy data.gamma)
      (Mesh2D.Euler.physical data.gamma (castArea data.normal))
      (eulerEntropyFlux data.gamma (castArea data.normal)) data.speed
      (castState data.left) (castState data.right) := by
  intro feasible
  unfold positiveDefectCheck at proved
  split at proved
  · contradiction
  · rename_i bounds checked
    have normalFit : AreaFits (constant p data.normal.1, constant p data.normal.2)
        (castArea data.normal) := ⟨constant_fits p data.normal.1, constant_fits p data.normal.2⟩
    have enclosure := encloseFace_sound terms (constant_fits p data.gamma) normalFit
      (constant_fits p data.speed) (toIntervals_fits p data.left) (toIntervals_fits p data.right)
      (show boxFaceData p terms data = .ok bounds from checked)
    simp only [unpack_pack] at enclosure
    have hi := ((faceEntropy_iff data.gamma (castArea data.normal) data.speed
      (castState data.left) (castState data.right)).1 feasible).2
    exact (not_lt_of_ge hi) ((Rat.cast_lt.mpr (of_decide_eq_true proved)).trans_le enclosure.2.2.2.2.2.2.1)


theorem verifyExactFace_admissible (p terms : Nat) (data : FaceData) {report : FaceEvidence}
    (success : verifyExactFace p terms data = .ok report) :
    1 < (data.gamma : ℝ) ∧ castState data.left ∈ Blocks.euler2DDomain data.gamma ∧
      castState data.right ∈ Blocks.euler2DDomain data.gamma := by
  have valid : admissibleData data := by
    by_contra invalid
    simp only [verifyExactFace, invalid, ↓reduceIte] at success
    split at success <;> cases success
  obtain ⟨gamma, _, left, right, pLeft, pRight⟩ := valid
  refine ⟨by exact_mod_cast gamma, ⟨Rat.cast_lt.mpr left, ?_⟩, ⟨Rat.cast_lt.mpr right, ?_⟩⟩
  · rw [← pressure_cast]
    exact_mod_cast pLeft
  · rw [← pressure_cast]
    exact_mod_cast pRight

end CFDLean.Exec.FV.Contracts.EulerFace
