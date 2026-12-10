import CFDLeanFP.BurgersFE.Local
import CFDLean.Exec.E1.Propagation
import CFDLean.Exec.E1.SSPRK3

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

open CFDLean.Exec.E1.SSPRK3

/-- An array is the binary64 representation of a fixed number of rational cells. -/
structure DecodedCells {n : Nat} (words : Array Float) (q : Fin n → ℚ) : Prop where
  size : words.size = n
  word : ∀ i, words[i.val]?.bind E1.value = some (q i)

private theorem DecodedCells.ofFn {n : Nat} {words : Fin n → Float} {q : Fin n → ℚ}
    (h : ∀ i, E1.value (words i) = some (q i)) : DecodedCells (Array.ofFn words) q :=
  ⟨by simp, fun i => by simpa [i.isLt] using h i⟩

private theorem fe_stage {n : Nat} [NeZero n] {old : Array Float} {q : Fin n → ℚ}
    {width dt : Float} {d t A T M : ℚ} (decoded : DecodedCells old q)
    (bounds : ∀ i, |q i| ≤ M) (hMA : M ≤ A) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (w : E1.value width = some d) (time : E1.value dt = some t)
    (ht : 0 ≤ t) (hT : t ≤ T) (hd : 0 < d) (safe : (forwardEuler A d T).peak ≤ maxFinite)
    (cap : 4*A*T ≤ d) :
    let D := (forwardEuler A d T).error
    ∃ r : Fin n → ℚ, DecodedCells (eulerStepArray width dt old) r ∧
      (∀ i, |r i| ≤ M+D) ∧
      ∀ i, |(r i : ℝ) - eulerStep (finGrid n) (d : ℝ) (t : ℝ) (Restart.real q) i| ≤ (D : ℝ) := by
  let next := eulerStepArray width dt old
  let oldCells (i : Fin n) : Float := old[i.val]'(by simpa only [decoded.size] using i.isLt)
  have sizeNext : next.size = n := by simp [next, eulerStepArray, decoded.size]
  let nextCells (i : Fin n) : Float := next[i.val]'(by simpa only [sizeNext] using i.isLt)
  have oldEq : Array.ofFn oldCells = old := by
    apply Array.ext
    · simp [decoded.size]
    · intro i h₁ h₂
      simp [oldCells]
  have nextEq : Array.ofFn nextCells = next := by
    apply Array.ext
    · simp [sizeNext]
    · intro i h₁ h₂
      simp [nextCells]
  have decodeOld (i : Fin n) : E1.value (oldCells i) = some (q i) := by
    have hi : i.val < old.size := by simpa only [decoded.size] using i.isLt
    simpa only [oldCells, Array.getElem?_eq_getElem hi, Option.bind_some] using decoded.word i
  have observed : let ws := Array.ofFn oldCells
                  let physics := FV1DDriver.burgersPhysics .firstOrder (.uniform width) ws.size
                  Array.ofFn nextCells = (FV1DDriver.observedStep (M := Id) .forwardEuler (fun _ _ => ())
                    (physics.fe dt) physics.blend ws : Array Float) := by
    dsimp
    rw [nextEq, oldEq]
    exact (Method.sharedStep_eq .forwardEuler width dt old).symm.trans
      (firstOrder_native_dispatch .forwardEuler 0 width 0 dt old)
  obtain ⟨r, hr, error⟩ := local_index decodeOld (fun i => (bounds i).trans hMA)
    w time (by simpa [abs_of_nonneg ht] using hT) hd safe observed
  have ideal := Restart.halfCFL_mem .forwardEuler hd ht hM
    (cfl_at hA ht hT hMA cap) (Restart.shared_real bounds)
  refine ⟨r, ?_, ?_, error⟩
  · change DecodedCells next r
    rw [← nextEq]
    exact DecodedCells.ofFn hr
  · intro i
    have idealAt : |Restart.realStep .forwardEuler d t (Restart.real q) i| ≤ (M : ℝ) :=
      abs_le.mpr ⟨ideal.1 i, ideal.2 i⟩
    exact_mod_cast abs_step_le (error i) idealAt

private theorem blend_stage {n : Nat} {left right : Array Float} {u v : Fin n → ℚ}
    {aWord bWord : Float} {a b A M : ℚ} (leftDecoded : DecodedCells left u)
    (rightDecoded : DecodedCells right v) (aDecoded : E1.value aWord = some a)
    (bDecoded : E1.value bWord = some b) (leftBound : ∀ i, |u i| ≤ M)
    (rightBound : ∀ i, |v i| ≤ M) (hM : 0 ≤ M) (hMA : M ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (convex : a+b ≤ 1) (safe : (blendBound A a b).peak ≤ maxFinite) :
    let R := (blendBound A a b).error
    ∃ z : Fin n → ℚ, DecodedCells (axpby aWord left bWord right) z ∧
      (∀ i, |z i| ≤ M+R) ∧
      ∀ i, |(z i : ℝ) - mix (a : ℝ) (Restart.real u) (b : ℝ) (Restart.real v) i| ≤ (R : ℝ) := by
  intro R
  let next := axpby aWord left bWord right
  have sizeNext : next.size = n := by simp [next, axpby, leftDecoded.size, rightDecoded.size]
  have cell (i : Fin n) : ∃ q, next[i.val]?.bind E1.value = some q ∧
      |q - (a*u i+b*v i)| ≤ R := by
    have hL : i.val < left.size := by simpa only [leftDecoded.size] using i.isLt
    have hR : i.val < right.size := by simpa only [rightDecoded.size] using i.isLt
    obtain ⟨_, _, q, value, error⟩ := blend_cell_finite aDecoded bDecoded
      (by simpa only [Array.getElem?_eq_getElem hL, Option.bind_some] using leftDecoded.word i)
      (by simpa only [Array.getElem?_eq_getElem hR, Option.bind_some] using rightDecoded.word i)
      ((leftBound i).trans hMA) ((rightBound i).trans hMA) safe
    have hN : i.val < next.size := by simpa only [sizeNext] using i.isLt
    refine ⟨q, ?_, error⟩
    rw [Array.getElem?_eq_getElem hN, Option.bind_some]
    simpa only [next, axpby, Array.getElem_zipWith] using value
  choose z hz defect using cell
  refine ⟨z, ⟨sizeNext,hz⟩, ?_, ?_⟩
  · intro i
    have ideal : |a*u i+b*v i| ≤ M := calc
      _ ≤ |a*u i| + |b*v i| := abs_add_le ..
      _ ≤ a*M + b*M := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left (leftBound i) ha)
          (mul_le_mul_of_nonneg_left (rightBound i) hb)
      _ = (a+b)*M := by ring
      _ ≤ M := by simpa only [one_mul] using mul_le_mul_of_nonneg_right convex hM
    rw [show z i = (z i - (a*u i+b*v i)) + (a*u i+b*v i) by ring]
    exact (abs_add_le ..).trans (by linarith [defect i])
  · intro i
    change |(z i : ℝ) - ((a : ℝ)*(u i : ℝ)+(b : ℝ)*(v i : ℝ))| ≤ (R : ℝ)
    exact_mod_cast defect i

private theorem coefficient_value {i : Nat} {word reference : Float} {r : ℚ}
    (matchWords : kernelCoefficientWords = coefficientWords)
    (native : kernelCoefficientWords[i]? = some word.toBits)
    (expected : coefficientWords[i]? = some reference.toBits)
    (decoded : E1.value reference = some r) : E1.value word = some r := by
  have same := native.symm.trans (matchWords ▸ expected)
  rw [toBits_injective (Option.some.inj same)]
  exact decoded

private theorem blend_error_nonneg {A a b : ℚ} (hA : 0 ≤ A) : 0 ≤ (blendBound A a b).error :=
  (sum_nonnegative
    (product_nonnegative (input_nonnegative (abs_nonneg a)) (input_nonnegative hA))
    (product_nonnegative (input_nonnegative (abs_nonneg b)) (input_nonnegative hA))).2

def stageBudgets (A d T : ℚ) : Budgets :=
  let D := (forwardEuler A d T).error
  ⟨D, D, (blendBound A (3/4) (1/4)).error, D, (blendBound A thirdQ twoThirdsQ).error⟩

def stageGrowth (A d T : ℚ) : ℚ :=
  let b := stageBudgets A d T
  3*b.e1+b.r2+b.r3

/-- All five outputs of the binary64 SSPRK3 observation are finite and obey the stage bounds. -/
theorem step_bound {n : Nat} [NeZero n] {old : Array Float} {u : Fin n → ℚ}
    {width dt : Float} {d t A T M : ℚ} (decoded : DecodedCells old u)
    (inputBound : ∀ i, |u i| ≤ M) (hM : 0 ≤ M) (hA : 0 ≤ A) (nonnegCap : 0 ≤ T)
    (w : E1.value width = some d) (time : E1.value dt = some t)
    (ht : 0 ≤ t) (hT : t ≤ T) (hd : 0 < d)
    (feSafe : (forwardEuler A d T).peak ≤ maxFinite)
    (midSafe : (blendBound A (3/4) (1/4)).peak ≤ maxFinite)
    (endSafe : (blendBound A thirdQ twoThirdsQ).peak ≤ maxFinite)
    (cap : 4*A*T ≤ d) (retained : M + stageGrowth A d T ≤ A)
    (words : kernelCoefficientWords = coefficientWords) :
    let b := stageBudgets A d T
    let obs := observe width dt old b
    ∃ y₁ y₂ z y₃ final : Fin n → ℚ,
      DecodedCells obs.first y₁ ∧ DecodedCells obs.second y₂ ∧ DecodedCells obs.blend z ∧
      DecodedCells obs.third y₃ ∧ DecodedCells obs.output final ∧
      (∀ i, |y₁ i| ≤ M+b.e1) ∧ (∀ i, |y₂ i| ≤ M+2*b.e1) ∧
      (∀ i, |z i| ≤ M+2*b.e1+b.r2) ∧ (∀ i, |y₃ i| ≤ M+3*b.e1+b.r2) ∧
      (∀ i, |final i| ≤ M+stageGrowth A d T) ∧
      (d : ℝ) * Time.l1Distance (Restart.real final) (Restart.realStep .ssprk3 d t (Restart.real u)) ≤
        (n : ℝ) * (d : ℝ) * (localBudget A b : ℝ) := by
  intro b obs
  let D := (forwardEuler A d T).error
  let R₂ := (blendBound A (3/4) (1/4)).error
  let R₃ := (blendBound A thirdQ twoThirdsQ).error
  have d0 : 0 ≤ D := error_nonneg hA hd nonnegCap
  have r20 : 0 ≤ R₂ := blend_error_nonneg hA
  have r30 : 0 ≤ R₃ := blend_error_nonneg hA
  change M+(3*D+R₂+R₃) ≤ A at retained
  have c₀ : E1.value (Scalar.threeQuarters : Float) = some (3/4) :=
    coefficient_value (i := 0) (reference := Float.ofBits 0x3fe8000000000000) words
      (by simp [kernelCoefficientWords]) (by decide +kernel) (by
        change some ((6755399441055744 : ℚ) * (2 : ℚ) ^ (-53 : ℤ)) = some (3/4)
        norm_num)
  have c₁ : E1.value (Scalar.quarter : Float) = some (1/4) :=
    coefficient_value (i := 1) (reference := Float.ofBits 0x3fd0000000000000) words
      (by simp [kernelCoefficientWords]) (by decide +kernel) (by
        change some ((4503599627370496 : ℚ) * (2 : ℚ) ^ (-54 : ℤ)) = some (1/4)
        norm_num)
  have c₂ : E1.value (Scalar.third : Float) = some thirdQ :=
    coefficient_value (i := 2) (reference := Float.ofBits 0x3fd5555555555555) words
      (by simp [kernelCoefficientWords]) (by decide +kernel) (by
        change some ((6004799503160661 : ℚ) * (2 : ℚ) ^ (-54 : ℤ)) = some (thirdQ)
        norm_num [thirdQ])
  have c₃ : E1.value (Scalar.twoThirds : Float) = some twoThirdsQ :=
    coefficient_value (i := 3) (reference := Float.ofBits 0x3fe5555555555555) words
      (by simp [kernelCoefficientWords]) (by decide +kernel) (by
        change some ((6004799503160661 : ℚ) * (2 : ℚ) ^ (-53 : ℤ)) = some (twoThirdsQ)
        norm_num [twoThirdsQ])
  obtain ⟨y₁, dy₁, ay₁, ey₁⟩ := fe_stage decoded inputBound (by linarith) hM hA w time ht hT hd feSafe cap
  have ay₁' : ∀ i, |y₁ i| ≤ M+D := ay₁
  obtain ⟨y₂, dy₂, ay₂, ey₂⟩ := fe_stage dy₁ ay₁' (by linarith) (by linarith)
    hA w time ht hT hd feSafe cap
  have ay₂' (i : Fin n) : |y₂ i| ≤ M+2*D := (ay₂ i).trans (by change M+D+D ≤ _; linarith)
  obtain ⟨z, dz, az, ez⟩ := blend_stage decoded dy₂ c₀ c₁
    (fun i => (inputBound i).trans (by linarith)) ay₂' (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) midSafe
  have az' : ∀ i, |z i| ≤ M+2*D+R₂ := az
  obtain ⟨y₃, dy₃, ay₃, ey₃⟩ := fe_stage dz az' (by linarith) (by linarith)
    hA w time ht hT hd feSafe cap
  have ay₃' (i : Fin n) : |y₃ i| ≤ M+3*D+R₂ := (ay₃ i).trans (by change M+2*D+R₂+D ≤ _; linarith)
  obtain ⟨out, dout, aout, eout⟩ := blend_stage decoded dy₃ c₂ c₃
    (fun i => (inputBound i).trans (by linarith)) ay₃' (by linarith) (by linarith)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) endSafe
  refine ⟨y₁, y₂, z, y₃, out, dy₁, dy₂, dz, dy₃, dout, ay₁', ay₂', az', ay₃', ?_, ?_⟩
  · intro i
    exact (aout i).trans (by change M+3*D+R₂+R₃ ≤ M+(3*D+R₂+R₃); linarith)
  have stepCFL : 4*A*t ≤ d := (mul_le_mul_of_nonneg_left hT (by positivity)).trans cap
  have boxU : Restart.real u ∈ Box n (A : ℝ) :=
    Restart.shared_real (fun i => (inputBound i).trans (by linarith))
  have box₁ : Restart.real y₁ ∈ Box n (A : ℝ) :=
    Restart.shared_real (fun i => (ay₁' i).trans (by linarith))
  have boxZ : Restart.real z ∈ Box n (A : ℝ) :=
    Restart.shared_real (fun i => (az' i).trans (by linarith))
  have box₃ : Restart.real y₃ ∈ Box n (A : ℝ) :=
    Restart.shared_real (fun i => (ay₃' i).trans (by linarith))
  have ez' : ∀ i, |Restart.real z i - mix (3/4) (Restart.real u) (1/4) (Restart.real y₂) i| ≤
      (b.r2 : ℝ) := by
    change ∀ i, |(z i : ℝ) - mix (3/4) (Restart.real u) (1/4) (Restart.real y₂) i| ≤
      ((blendBound A (3/4) (1/4)).error : ℝ)
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using ez
  have bound := local_bound (u := Restart.real u) (y₁ := Restart.real y₁) (y₂ := Restart.real y₂)
    (z := Restart.real z) (y₃ := Restart.real y₃) (w := Restart.real out)
    (by exact_mod_cast hd) (by exact_mod_cast ht) (by exact_mod_cast hA)
    (by exact_mod_cast stepCFL) boxU box₁ boxZ box₃ b ey₁ ey₂ ez' ey₃ eout
  change (d : ℝ) * Time.l1Distance (Restart.real out) (ssprk3Step (finGrid n) (d : ℝ) (t : ℝ) (Restart.real u)) ≤ _
  simpa only [localBudget, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using bound


theorem DecodedCells.unique {n : Nat} {words : Array Float} {q r : Fin n → ℚ}
    (hq : DecodedCells words q) (hr : DecodedCells words r) : q = r := by
  funext i
  exact Option.some.inj ((hq.word i).symm.trans (hr.word i))

/-- The box and weighted error bound hold at every prefix of the decoded SSPRK3 schedule. -/
theorem ssprk3_trajectory_prefix {n : Nat} [NeZero n] {width : Float} {d A T B₀ : ℚ}
    (steps K : Nat) (count : steps ≤ K) (native : Nat → Array Float) (dt : Nat → Float)
    (times : Nat → ℚ) (initial : Fin n → ℚ)
    (inputDecoded : DecodedCells (native 0) initial) (initialBound : ∀ i, |initial i| ≤ B₀)
    (w : E1.value width = some d) (hd : 0 < d) (hA : 0 ≤ A) (nonnegCap : 0 ≤ T)
    (schedule : ∀ j < steps, E1.value (dt j) = some (times j) ∧ 0 ≤ times j ∧ times j ≤ T)
    (observed : ∀ j < steps,
      native (j+1) = (observe width (dt j) (native j) (stageBudgets A d T)).output)
    (feSafe : (forwardEuler A d T).peak ≤ maxFinite)
    (midSafe : (blendBound A (3/4) (1/4)).peak ≤ maxFinite)
    (endSafe : (blendBound A thirdQ twoThirdsQ).peak ≤ maxFinite)
    (cap : 4*A*T ≤ d) (retained : B₀ + (K : ℚ)*stageGrowth A d T ≤ A)
    (words : kernelCoefficientWords = coefficientWords) (k : Nat) (within : k ≤ steps) :
    let exactState := exactTrajectory (d : ℝ) (fun j => (times j : ℝ)) (Restart.real initial) k
    ∃ qs : Fin n → ℚ, DecodedCells (native k) qs ∧
      (∀ i, |qs i| ≤ B₀ + (k : ℚ)*stageGrowth A d T) ∧
      exactState ∈ Box n (B₀ : ℝ) ∧
      (d : ℝ) * Time.l1Distance (Restart.real qs) exactState ≤
        (k : ℝ) * n * (d : ℝ) * (localBudget A (stageBudgets A d T) : ℝ) := by
  let G := stageGrowth A d T
  let b := stageBudgets A d T
  let M (j : Nat) : ℚ := B₀ + (j : ℚ)*G
  have B₀_nonneg : 0 ≤ B₀ :=
    (abs_nonneg (initial ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)).trans (initialBound _)
  have G_nonneg : 0 ≤ G := by
    change 0 ≤ 3*(forwardEuler A d T).error+(blendBound A (3/4) (1/4)).error+
        (blendBound A thirdQ twoThirdsQ).error
    exact add_nonneg
      (add_nonneg (mul_nonneg (by decide) (error_nonneg hA hd nonnegCap)) (blend_error_nonneg hA))
      (blend_error_nonneg hA)
  have M_nonneg (j : Nat) : 0 ≤ M j := add_nonneg B₀_nonneg (mul_nonneg (by positivity) G_nonneg)
  have M_le (j : Nat) (hj : j ≤ steps) : M j ≤ A := by
    have cast : (j : ℚ) ≤ K := by exact_mod_cast hj.trans count
    exact (add_le_add (le_refl B₀) (mul_le_mul_of_nonneg_right cast G_nonneg)).trans retained
  have advance (j : Nat) (hj : j < steps) (q : Fin n → ℚ) (dec : DecodedCells (native j) q)
      (amp : ∀ i, |q i| ≤ M j) :
      ∃ r : Fin n → ℚ, DecodedCells (native (j+1)) r ∧ (∀ i, |r i| ≤ M (j+1)) ∧
        (d : ℝ) * Time.l1Distance (Restart.real r) (Restart.realStep .ssprk3 d (times j) (Restart.real q)) ≤
          (n : ℝ) * (d : ℝ) * (localBudget A b : ℝ) := by
    obtain ⟨hdt, t0, tCap⟩ := schedule j hj
    have growth : M j+G = M (j+1) := by simp only [M, Nat.cast_add, Nat.cast_one]; ring
    obtain ⟨_, _, _, _, out, _, _, _, _, outDec, _, _, _, _, outAmp, error⟩ :=
      step_bound dec amp (M_nonneg j) hA nonnegCap w hdt t0 tCap hd feSafe midSafe endSafe cap
        (by rw [growth]; exact M_le (j+1) hj) words
    refine ⟨out, ?_, ?_, error⟩
    · simpa only [observed j hj] using outDec
    · intro i
      simpa only [← growth] using outAmp i
  have all (j : Nat) (hj : j ≤ steps) : ∃ q : Fin n → ℚ, DecodedCells (native j) q ∧ ∀ i, |q i| ≤ M j := by
    induction j with
    | zero => exact ⟨initial, inputDecoded, fun i => by simpa [M] using initialBound i⟩
    | succ j ih =>
      obtain ⟨q, dec, amp⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨r, dec', amp', _⟩ := advance j hj q dec amp
      exact ⟨r, dec', amp'⟩
  choose! q decoded bounds using all
  have initialEq : q 0 = initial := (decoded 0 (Nat.zero_le _)).unique inputDecoded
  have tCFL (j : Nat) (hj : j < steps) : 4*A*times j ≤ d :=
    (mul_le_mul_of_nonneg_left (schedule j hj).2.2 (by positivity)).trans cap
  have box (j : Nat) (hj : j ≤ steps) : Restart.real (q j) ∈ Box n (A : ℝ) :=
    Restart.shared_real (fun i => (bounds j hj i).trans (M_le j hj))
  have localError (j : Nat) (hj : j < steps) :
      (d : ℝ) * Time.l1Distance (Restart.real (q (j+1)))
        (ssprk3Step (finGrid n) (d : ℝ) (times j : ℝ) (Restart.real (q j))) ≤
        (n : ℝ) * (d : ℝ) * (localBudget A b : ℝ) := by
    obtain ⟨r, next, _, error⟩ := advance j hj (q j) (decoded j hj.le) (bounds j hj.le)
    rw [(decoded (j+1) hj).unique next]
    exact error
  have error := SSPRK3.propagation_bound (n := n) (A := (A : ℝ)) (dx := (d : ℝ))
    (by exact_mod_cast hd) (by exact_mod_cast hA) (fun j => (times j : ℝ)) (fun j => Restart.real (q j))
    (fun _ => (localBudget A b : ℝ)) steps
    (fun j hj => ⟨by exact_mod_cast (schedule j hj).2.1, by exact_mod_cast tCFL j hj⟩)
    box localError k within
  have initial_le : B₀ ≤ A := (by simpa [M] using M_le 0 (Nat.zero_le steps))
  have exactBox (j : Nat) (hj : j ≤ steps) :
      exactTrajectory (d : ℝ) (fun j => (times j : ℝ)) (Restart.real initial) j ∈ Box n (B₀ : ℝ) := by
    induction j with
    | zero => exact Restart.shared_real initialBound
    | succ j ih =>
      have nonnegative := (schedule j hj).2.1
      have cfl : 4*B₀*times j ≤ d := by
        have h := mul_le_mul_of_nonneg_right initial_le nonnegative
        linarith [tCFL j hj]
      exact ssprk3Step_mem_sharedBox (finGrid n) (dx := (d : ℝ)) (dt := (times j : ℝ))
        (A := (B₀ : ℝ)) (by exact_mod_cast hd)
        (by exact_mod_cast nonnegative) (by exact_mod_cast B₀_nonneg) (by exact_mod_cast cfl)
        (ih (Nat.le_of_succ_le hj))
  refine ⟨q k, decoded k within, bounds k within, exactBox k within, ?_⟩
  have h := error.2
  rw [initialEq] at h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h.trans_eq (by ring)

/-- The modeled SSPRK3 coefficients have the four frozen E1S words. -/
theorem fp3_coefficient_words : kernelCoefficientWords = coefficientWords := by decide +kernel

-- Same decoded width, time cap, amplitude and four-step horizon as the compiled replay.
example :
    let A : ℚ := 17/16
    let d : ℚ := 1/4
    let T : ℚ := 1/32
    (forwardEuler A d T).peak ≤ maxFinite ∧
    (blendBound A (3/4) (1/4)).peak ≤ maxFinite ∧
    (blendBound A thirdQ twoThirdsQ).peak ≤ maxFinite ∧
    4*A*T ≤ d ∧ 1 + 4*stageGrowth A d T ≤ A := by decide +kernel

example : ¬ (4 * (17/16 : ℚ) * ((1/4) * (2/5) / (17/16)) ≤ 1/4) := by decide +kernel

end CFDLeanFP.BurgersFE
