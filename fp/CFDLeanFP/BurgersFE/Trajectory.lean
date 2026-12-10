import CFDLeanFP.BurgersFE.Local
import CFDLean.Exec.E1.Propagation

namespace CFDLeanFP.BurgersFE
open CFDLean CFDLean.Exec FV.Contracts.APriori FV.Contracts.Certification
open E1 E1.Interval Burgers.Rusanov

private theorem local_index {n : Nat} [NeZero n] {old next : Fin n → Float} {q : Fin n → ℚ}
    {width dt : Float} {B d T t : ℚ} (decoded : ∀ i, E1.value (old i) = some (q i))
    (bounds : ∀ i, |q i| ≤ B) (w : E1.value width = some d) (time : E1.value dt = some t)
    (ht : |t| ≤ T) (hd : 0 < d) (safe : (forwardEuler B d T).peak ≤ maxFinite)
    (step : let a := Array.ofFn old
            let p := FV1DDriver.burgersPhysics .firstOrder (.uniform width) a.size
            Array.ofFn next = (FV1DDriver.observedStep (M := Id) .forwardEuler (fun _ _ => ())
              (p.fe dt) p.blend a : Array Float)) :
    ∃ r : Fin n → ℚ, (∀ i, E1.value (next i) = some (r i)) ∧ ∀ i,
      |(r i : ℝ) - Restart.realStep .forwardEuler d t (Restart.real q) i| ≤ ((forwardEuler B d T).error : ℝ) := by
  have ref := (firstOrder_real_dispatch .forwardEuler d t (Array.ofFn (Restart.real q))).symm.trans
    (firstOrder_reference .forwardEuler d t (Restart.real q))
  have perCell (i : Fin n) : ∃ v : ℚ, E1.value (next i) = some v ∧
      |(v : ℝ) - Restart.realStep .forwardEuler d t (Restart.real q) i| ≤ ((forwardEuler B d T).error : ℝ) := by
    obtain ⟨v,z,h,zval,err⟩ := local_defect decoded bounds w time ht hd safe i
    rw [← step] at h
    change (FV1D.burgersStep .firstOrder .forwardEuler (.uniform (d : ℝ)) (t : ℝ)
      (Array.ofFn (Restart.real q)))[i.val]? = some z at zval
    change FV1D.burgersStep .firstOrder .forwardEuler (.uniform (d : ℝ)) (t : ℝ) (Array.ofFn (Restart.real q)) = _ at ref
    rw [ref] at zval
    simp [i.isLt] at h zval
    exact ⟨v,h,zval.symm ▸ err⟩
  choose r decoded' bound using perCell
  exact ⟨r,decoded',bound⟩

private def Nonnegative (x : Bound) : Prop := 0 ≤ x.magnitude ∧ 0 ≤ x.error

private theorem input_nonnegative {m : ℚ} (hm : 0 ≤ m) : Nonnegative (.input m) := ⟨hm, le_rfl⟩

private theorem round_nonnegative {m e allowance peak : ℚ} (hm : 0 ≤ m) (he : 0 ≤ e)
    (ha : 0 ≤ allowance) : Nonnegative (.round m e allowance peak) := by
  have hr : 0 ≤ unitRoundoff := by unfold unitRoundoff; positivity
  exact ⟨hm, add_nonneg (add_nonneg he (mul_nonneg hr (add_nonneg hm he))) ha⟩

private theorem sum_nonnegative {a b : Bound} (ha : Nonnegative a) (hb : Nonnegative b) :
    Nonnegative (a.sum b) :=
  round_nonnegative (add_nonneg ha.1 hb.1) (add_nonneg ha.2 hb.2) le_rfl

private theorem product_nonnegative {a b : Bound} (ha : Nonnegative a) (hb : Nonnegative b) :
    Nonnegative (a.product b) := by
  have hu : 0 ≤ underflowError := by unfold underflowError; positivity
  exact round_nonnegative (mul_nonneg ha.1 hb.1)
    (add_nonneg (add_nonneg (mul_nonneg ha.1 hb.2) (mul_nonneg hb.1 ha.2)) (mul_nonneg ha.2 hb.2)) hu

private theorem quotient_nonnegative {a : Bound} {d : ℚ} (ha : Nonnegative a) (hd : 0 < d) :
    Nonnegative (a.quotient d) := by
  have hu : 0 ≤ underflowError := by unfold underflowError; positivity
  exact round_nonnegative (div_nonneg ha.1 hd.le) (div_nonneg ha.2 hd.le) hu

private theorem error_nonneg {B d T : ℚ} (hB : 0 ≤ B) (hd : 0 < d) (hT : 0 ≤ T) :
    0 ≤ (forwardEuler B d T).error := by
  have two : (0 : ℚ) < 2 := by decide
  have cell := input_nonnegative hB
  have flux := quotient_nonnegative (product_nonnegative cell cell) two
  have speed := quotient_nonnegative cell two
  have face := sum_nonnegative (quotient_nonnegative (sum_nonnegative flux flux) two)
    (product_nonnegative speed (sum_nonnegative cell cell))
  exact (sum_nonnegative cell
    (product_nonnegative (input_nonnegative hT) (quotient_nonnegative (sum_nonnegative face face) hd))).2

private theorem abs_step_le {a b e A : ℝ} (localError : |a - b| ≤ e) (ideal : |b| ≤ A) :
    |a| ≤ A + e := by
  rw [show a = (a - b) + b by ring]
  exact (abs_add_le ..).trans (by linarith)

private theorem cfl_at {B d T t A : ℚ} (hB : 0 ≤ B) (ht : 0 ≤ t) (hT : t ≤ T)
    (hA : A ≤ B) (cap : 4 * B * T ≤ d) : 2 * A * t ≤ d := by
  have ha := mul_le_mul_of_nonneg_right hA ht
  have hb := mul_le_mul_of_nonneg_left hT hB
  nlinarith [mul_nonneg hB ht]

/-- Every saved prefix of the uniform first-order FE trajectory has finite words, the
retained machine envelope, and a weighted L1 bound against the decoded schedule. -/
theorem trajectory_prefix {n : Nat} [NeZero n] {width : Float} {B₀ B d T : ℚ}
    (steps K : Nat) (count : steps ≤ K)
    (native : Nat → Fin n → Float) (dt : Nat → Float) (times : Nat → ℚ) (initial : Fin n → ℚ)
    (widthDecoded : E1.value width = some d) (positiveWidth : 0 < d)
    (initialDecoded : ∀ i, E1.value (native 0 i) = some (initial i))
    (initialBound : ∀ i, |initial i| ≤ B₀) (enlarged : B₀ ≤ B) (nonnegativeCap : 0 ≤ T)
    (schedule : ∀ j < steps, E1.value (dt j) = some (times j) ∧ 0 ≤ times j ∧ times j ≤ T)
    (observed : ∀ j < steps,
      let old := Array.ofFn (native j)
      let physics := FV1DDriver.burgersPhysics .firstOrder (.uniform width) old.size
      Array.ofFn (native (j+1)) = (FV1DDriver.observedStep (M := Id) .forwardEuler (fun _ _ => ())
        (physics.fe (dt j)) physics.blend old : Array Float))
    (safe : (forwardEuler B d T).peak ≤ maxFinite)
    (cfl : 4 * B * T ≤ d)
    (retained : B₀ + (K : ℚ) * (forwardEuler B d T).error ≤ B)
    (k : Nat) (within : k ≤ steps) :
    let D := (forwardEuler B d T).error
    let exactState := ((List.range k).map times).foldl
      (fun state t => Restart.realStep .forwardEuler d t state) (Restart.real initial)
    ∃ qs : Fin n → ℚ, (∀ i, E1.value (native k i) = some (qs i)) ∧
      (∀ i, |qs i| ≤ B₀ + (k : ℚ) * D) ∧
      exactState ∈ Set.Icc (fun _ => -(B₀ : ℝ)) (fun _ => (B₀ : ℝ)) ∧
      (d : ℝ) * Time.l1Distance (Restart.real qs) exactState ≤ (k : ℝ) * n * (d : ℝ) * (D : ℝ) := by
  let D := (forwardEuler B d T).error
  let exactState (j : Nat) := ((List.range j).map times).foldl
    (fun state t => Restart.realStep .forwardEuler d t state) (Restart.real initial)
  change ∃ qs : Fin n → ℚ, (∀ i, E1.value (native k i) = some (qs i)) ∧
    (∀ i, |qs i| ≤ B₀ + (k : ℚ) * D) ∧
    exactState k ∈ Set.Icc (fun _ => -(B₀ : ℝ)) (fun _ => (B₀ : ℝ)) ∧
    (d : ℝ) * Time.l1Distance (Restart.real qs) (exactState k) ≤ (k : ℝ) * n * (d : ℝ) * (D : ℝ)
  have nonnegInitial : 0 ≤ B₀ :=
    (abs_nonneg (initial ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)).trans (initialBound _)
  have nonnegEnvelope := nonnegInitial.trans enlarged
  have defectNonnegative : 0 ≤ D := error_nonneg nonnegEnvelope positiveWidth nonnegativeCap
  induction k with
  | zero =>
    exact ⟨initial, initialDecoded, by simpa using initialBound, Restart.shared_real initialBound,
      by simp [exactState, Time.l1Distance]⟩
  | succ k ih =>
    have stepIndex : k < steps := within
    obtain ⟨old, decoded, amplitude, exactBox, bound⟩ := ih stepIndex.le
    obtain ⟨timeDecoded, nonnegTime, boundedTime⟩ := schedule k stepIndex
    let A : ℚ := B₀ + (k : ℚ) * D
    have nonnegA : 0 ≤ A := add_nonneg nonnegInitial (mul_nonneg (by positivity) defectNonnegative)
    have envelope : A ≤ B := by
      have hk : (k : ℚ) ≤ K := by exact_mod_cast stepIndex.le.trans count
      exact (add_le_add_right (mul_le_mul_of_nonneg_right hk defectNonnegative) B₀).trans retained
    obtain ⟨new, newDecoded, localBound⟩ := local_index decoded
      (fun i => (amplitude i).trans envelope) widthDecoded timeDecoded (by simpa [abs_of_nonneg nonnegTime])
      positiveWidth safe (observed k stepIndex)
    have nextAmplitude (i : Fin n) : |new i| ≤ B₀ + ((k+1 : Nat) : ℚ) * D := by
      have ideal := Restart.halfCFL_mem .forwardEuler positiveWidth nonnegTime nonnegA
        (cfl_at nonnegEnvelope nonnegTime boundedTime envelope cfl) (Restart.shared_real amplitude)
      have idealAt : |Restart.realStep .forwardEuler d (times k) (Restart.real old) i| ≤ (A : ℝ) :=
        abs_le.mpr ⟨ideal.1 i, ideal.2 i⟩
      have total := abs_step_le (localBound i) idealAt
      have ratTotal : |new i| ≤ A + D := by exact_mod_cast total
      convert ratTotal using 1
      simp only [A, Nat.cast_add, Nat.cast_one]
      ring
    have exactNext : exactState (k+1) = Restart.realStep .forwardEuler d (times k) (exactState k) := by
      simp [exactState, List.range_succ, List.foldl_append]
    refine ⟨new, newDecoded, nextAmplitude, ?_, ?_⟩
    · rw [exactNext]
      exact Restart.halfCFL_mem .forwardEuler positiveWidth nonnegTime nonnegInitial
        (cfl_at nonnegEnvelope nonnegTime boundedTime enlarged cfl) exactBox
    have largeBox (state : Fin n → ℝ) (box : state ∈ Set.Icc (fun _ => -(A : ℝ)) (fun _ => (A : ℝ))) :
        state ∈ Set.Icc (fun _ => -(B : ℝ)) (fun _ => (B : ℝ)) := by
      have h : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast envelope
      exact ⟨fun i => (neg_le_neg h).trans (box.1 i), fun i => (box.2 i).trans h⟩
    have largeExact : exactState k ∈ Set.Icc (fun _ => -(B : ℝ)) (fun _ => (B : ℝ)) := by
      have h : (B₀ : ℝ) ≤ (B : ℝ) := by exact_mod_cast enlarged
      exact ⟨fun i => (neg_le_neg h).trans (exactBox.1 i), fun i => (exactBox.2 i).trans h⟩
    have stepCFL : 4 * B * times k ≤ d := by
      exact (mul_le_mul_of_nonneg_left boundedTime (by positivity)).trans cfl
    have contract := eulerStep_l1_contraction (finGrid n)
      (dx := (d : ℝ)) (dt := (times k : ℝ)) (A := (B : ℝ))
      (by exact_mod_cast positiveWidth) (by exact_mod_cast nonnegTime) (by exact_mod_cast stepCFL)
      (largeBox _ (Restart.shared_real amplitude)) largeExact
    change Time.l1Distance (Restart.realStep .forwardEuler d (times k) (Restart.real old))
      (Restart.realStep .forwardEuler d (times k) (exactState k)) ≤ _ at contract
    have dxNonnegative : 0 ≤ (d : ℝ) := by exact_mod_cast positiveWidth.le
    rw [exactNext]
    calc
      _ ≤ (d : ℝ) * (Time.l1Distance (Restart.real new) (Restart.realStep .forwardEuler d (times k) (Restart.real old)) +
        Time.l1Distance (Restart.realStep .forwardEuler d (times k) (Restart.real old))
          (Restart.realStep .forwardEuler d (times k) (exactState k))) :=
        mul_le_mul_of_nonneg_left (distance_triangle ..) dxNonnegative
      _ ≤ (d : ℝ) * ((n : ℝ) * (D : ℝ) + Time.l1Distance (Restart.real old) (exactState k)) :=
        mul_le_mul_of_nonneg_left (add_le_add (distance_le_budget localBound) contract) dxNonnegative
      _ = (d : ℝ) * n * (D : ℝ) + (d : ℝ) * Time.l1Distance (Restart.real old) (exactState k) := by ring
      _ ≤ (d : ℝ) * n * (D : ℝ) + (k : ℝ) * n * (d : ℝ) * (D : ℝ) := add_le_add_right bound _
      _ = _ := by push_cast; ring

-- At the initial CFL endpoint, keeping the initial envelope fails retention.
-- Enlarging the envelope to 17/16 then fails the CFL test.
example :
    let d : ℚ := 1/8
    let T : ℚ := 1/32
    4 * (1 : ℚ) * T = d ∧
      ¬ (1 + (forwardEuler 1 d T).error ≤ 1) ∧ ¬ (4 * (17/16 : ℚ) * T ≤ d) := by
  decide +kernel

end CFDLeanFP.BurgersFE
