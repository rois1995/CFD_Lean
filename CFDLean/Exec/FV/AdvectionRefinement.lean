import CFDLean.Exec.FV.Instances.Advection
import CFDLean.Exec.FV.PeriodicConservation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section

namespace CFDLean.Exec.FV.Periodic1D

open scoped BigOperators

variable {n : Nat}
variable (width : Fin n → ℝ) (velocity : ℝ)

theorem advectionStep_refines (reconstruct : ScalarReconstruction (mesh width 1))
    (time dt : ℝ) (u : Fin n → ℝ) (c : Fin n) :
    let transfer (f : Fin n) := velocity * (if 0 ≤ velocity
      then reconstruct u f (f, true) else reconstruct u (nextIdx f) (nextIdx f, false))
    (advectionStep width velocity reconstruct time dt u).get c =
      u c - dt / width c * (transfer c - transfer (prevIdx c)) := by
  rw [advectionStep, advancePeriodic_get]
  let model := Instances.advection velocity
  let traces := lift (m := mesh width 1) model (scalarComponents ℝ) reconstruct
    (fun c => #[c]) (cellIndex width 1) (incidenceIndex width 1)
  apply advanceFV_refines width model rfl rfl rfl rfl LinearMap.id width (fun _ => rfl)
    traces (upwind fun area => velocity * area) (fun v i => reconstruct v i.1 i)
    (fun l r => velocity * if 0 ≤ velocity then l else r) time dt u
  · rintro ⟨cell, side⟩
    change traces u (cell, side) = _
    unfold traces
    rw [lift_pair width 1 model _ _ _ _ _ _ rfl]
    rfl
  · intro l r
    simp [upwind]

theorem advectionStep_constants (reconstruct : ScalarReconstruction (mesh width 1))
    (time dt value : ℝ) (constantTrace : ∀ c side, reconstruct (fun _ => value) c (c, side) = value) :
    (advectionStep width velocity reconstruct time dt (fun _ => value)).get = fun _ => value := by
  funext c
  simp [advectionStep_refines, constantTrace]

theorem advectionStep_firstOrder (time dt : ℝ) (u : Fin n → ℝ) (c : Fin n) :
    (advectionStep width velocity firstOrder time dt u).get c = u c - dt / width c *
      (velocity * (if 0 ≤ velocity then u c else u (nextIdx c)) -
        velocity * (if 0 ≤ velocity then u (prevIdx c) else u c)) := by
  have inverse : nextIdx (prevIdx c) = c := by
    apply Fin.ext
    have bound := c.isLt
    simp only [nextIdx, prevIdx]
    rw [Nat.mod_add_mod, show c.val + n - 1 + 1 = c.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt bound]
  simpa only [firstOrder, inverse] using advectionStep_refines width velocity firstOrder time dt u c

theorem advectionStep_firstOrder_convex (time dt : ℝ) (u : Fin n → ℝ) (c : Fin n) :
    let courant := dt * |velocity| / width c
    (advectionStep width velocity firstOrder time dt u).get c =
      (1 - courant) * u c + courant * u (if 0 ≤ velocity then prevIdx c else nextIdx c) := by
  dsimp only
  rw [advectionStep_firstOrder]
  by_cases positive : 0 ≤ velocity
  · simp only [positive, ite_true, abs_of_nonneg positive]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  · simp only [positive, ite_false, abs_of_neg (lt_of_not_ge positive)]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring

theorem advectionStep_firstOrder_monotone (time dt : ℝ) (positive : ∀ c, 0 < width c)
    (forward : 0 ≤ dt) (cfl : ∀ c, dt * |velocity| ≤ width c) :
    Monotone (fun u => (advectionStep width velocity firstOrder time dt u).get) := by
  intro u v huv c
  dsimp only
  rw [advectionStep_firstOrder_convex, advectionStep_firstOrder_convex]
  have courantNonneg : 0 ≤ dt * |velocity| / width c := div_nonneg (mul_nonneg forward (abs_nonneg _)) (positive c).le
  have courantLeOne : dt * |velocity| / width c ≤ 1 :=
    (div_le_one (positive c)).mpr (cfl c)
  exact add_le_add (mul_le_mul_of_nonneg_left (huv c) (sub_nonneg.mpr courantLeOne))
    (mul_le_mul_of_nonneg_left (huv _) courantNonneg)

theorem advectionStep_firstOrder_constants (time dt value : ℝ) :
    (advectionStep width velocity firstOrder time dt (fun _ => value)).get = fun _ => value :=
  advectionStep_constants width velocity firstOrder time dt value (fun _ _ => rfl)

private theorem bounds_of_monotone {step : (Fin n → ℝ) → Fin n → ℝ}
    (ordered : Monotone step) (fixes : ∀ value, step (fun _ => value) = fun _ => value)
    {lo hi : ℝ} {u : Fin n → ℝ} (bounds : ∀ c, lo ≤ u c ∧ u c ≤ hi) (c : Fin n) :
    lo ≤ step u c ∧ step u c ≤ hi := by
  have lower := ordered (a := fun _ => lo) (b := u) fun i => (bounds i).1
  have upper := ordered (a := u) (b := fun _ => hi) fun i => (bounds i).2
  rw [fixes] at lower upper
  exact ⟨lower c, upper c⟩

theorem advectionStep_firstOrder_bounds (time dt lo hi : ℝ) (positive : ∀ c, 0 < width c)
    (forward : 0 ≤ dt) (cfl : ∀ c, dt * |velocity| ≤ width c) {u : Fin n → ℝ}
    (bounds : ∀ c, lo ≤ u c ∧ u c ≤ hi) (c : Fin n) :
    lo ≤ (advectionStep width velocity firstOrder time dt u).get c ∧
      (advectionStep width velocity firstOrder time dt u).get c ≤ hi :=
  bounds_of_monotone (advectionStep_firstOrder_monotone width velocity time dt positive forward cfl)
    (advectionStep_firstOrder_constants width velocity time dt) bounds c

theorem advectionStep_weightedAmount (reconstruct : ScalarReconstruction (mesh width 1))
    (time dt : ℝ) (positive : ∀ c, 0 < width c) (u : Fin n → ℝ) :
    ∑ c, width c * (advectionStep width velocity reconstruct time dt u).get c = ∑ c, width c * u c := by
  rw [advectionStep, advancePeriodic_get]
  let model := Instances.advection velocity
  let traces := lift (m := mesh width 1) model (scalarComponents ℝ) reconstruct
    (fun c => #[c]) (cellIndex width 1) (incidenceIndex width 1)
  let transfer (t : ℝ) (v : Fin n → ℝ) :=
    transfers (m := mesh width 1) (upwind fun area => velocity * area)
      (fun _ _ tag _ => nomatch tag) t (traces v)
  exact weightedAmount_advanceFV width model rfl rfl rfl rfl positive transfer LinearMap.id time dt u

/-- The order and amount argument for a finite set with positive cell volumes. -/
theorem weightedL1_nonexpansion (positive : ∀ c, 0 < width c) (step : (Fin n → ℝ) → Fin n → ℝ)
    (ordered : Monotone step) (conservative : ∀ u, ∑ c, width c * step u c = ∑ c, width c * u c)
    (u v : Fin n → ℝ) :
    ∑ c, width c * |step u c - step v c| ≤ ∑ c, width c * |u c - v c| := by
  calc
    _ ≤ ∑ c, width c * (step (u ⊔ v) c - step (u ⊓ v) c) := by
      apply Finset.sum_le_sum
      intro c _
      apply mul_le_mul_of_nonneg_left _ (positive c).le
      have lowerU := ordered (inf_le_left : u ⊓ v ≤ u) c
      have lowerV := ordered (inf_le_right : u ⊓ v ≤ v) c
      have upperU := ordered (le_sup_left : u ≤ u ⊔ v) c
      have upperV := ordered (le_sup_right : v ≤ u ⊔ v) c
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = ∑ c, width c * ((u ⊔ v) c - (u ⊓ v) c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, conservative]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      change max (u i) (v i) - min (u i) (v i) = |u i - v i|
      rcases le_total (u i) (v i) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

theorem advectionStep_firstOrder_nonexpansion (time dt : ℝ) (positive : ∀ c, 0 < width c)
    (forward : 0 ≤ dt) (cfl : ∀ c, dt * |velocity| ≤ width c) (u v : Fin n → ℝ) :
    let step (u : Fin n → ℝ) := (advectionStep width velocity firstOrder time dt u).get
    ∑ c, width c * |step u c - step v c| ≤ ∑ c, width c * |u c - v c| :=
  weightedL1_nonexpansion width positive _
    (advectionStep_firstOrder_monotone width velocity time dt positive forward cfl)
    (advectionStep_weightedAmount width velocity firstOrder time dt positive) u v

private theorem advectionBlend_monotone {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {u u' v v' : Fin n → ℝ} (hu : u ≤ u') (hv : v ≤ v') :
    blend (m := mesh width 1) (Instances.advection velocity) a u b v ≤
      blend (Instances.advection velocity) a u' b v' := fun c =>
  add_le_add (mul_le_mul_of_nonneg_left (hu c) ha) (mul_le_mul_of_nonneg_left (hv c) hb)

theorem advectionSSPRK2_firstOrder_monotone (time dt : ℝ) (positive : ∀ c, 0 < width c)
    (forward : 0 ≤ dt) (cfl : ∀ c, dt * |velocity| ≤ width c) :
    Monotone (fun u => (advectionRun width velocity firstOrder (ssprk2Tableau 1) time dt u).get) := by
  have fe := advectionStep_firstOrder_monotone width velocity time dt positive forward cfl
  intro u v huv
  simp only [advectionRun, periodicRun_get, ssprk2Tableau_autonomous]
  apply advectionBlend_monotone width velocity (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show 0 ≤ (1/2 : ℝ) by norm_num) huv (fe (fe huv))

theorem advectionSSPRK3_firstOrder_monotone (time dt : ℝ) (positive : ∀ c, 0 < width c)
    (forward : 0 ≤ dt) (cfl : ∀ c, dt * |velocity| ≤ width c) :
    Monotone (fun u => (advectionRun width velocity firstOrder (ssprk3Tableau 1) time dt u).get) := by
  have fe := advectionStep_firstOrder_monotone width velocity time dt positive forward cfl
  intro u v huv
  simp only [advectionRun, periodicRun_get, ssprk3Tableau_autonomous]
  exact advectionBlend_monotone width velocity (show 0 ≤ (1/3 : ℝ) by norm_num)
    (show 0 ≤ (2/3 : ℝ) by norm_num) huv
    (fe (advectionBlend_monotone width velocity (show 0 ≤ (3/4 : ℝ) by norm_num)
      (show 0 ≤ (1/4 : ℝ) by norm_num) huv (fe (fe huv))))

theorem advectionSSPRK2_firstOrder_nonexpansion (time dt : ℝ) (positive : ∀ c, 0 < width c)
    (forward : 0 ≤ dt) (cfl : ∀ c, dt * |velocity| ≤ width c) (u v : Fin n → ℝ) :
    let step (u : Fin n → ℝ) := (advectionRun width velocity firstOrder (ssprk2Tableau 1) time dt u).get
    ∑ c, width c * |step u c - step v c| ≤ ∑ c, width c * |u c - v c| :=
  weightedL1_nonexpansion width positive _
    (advectionSSPRK2_firstOrder_monotone width velocity time dt positive forward cfl)
    (by
      intro state
      rw [advectionRun, periodicRun_get]
      exact weightedAmount_ssprk2 width (Instances.advection velocity) rfl rfl LinearMap.id _
        (advectionStep_weightedAmount width velocity firstOrder time dt positive) state) u v

theorem advectionSSPRK3_firstOrder_nonexpansion (time dt : ℝ) (positive : ∀ c, 0 < width c)
    (forward : 0 ≤ dt) (cfl : ∀ c, dt * |velocity| ≤ width c) (u v : Fin n → ℝ) :
    let step (u : Fin n → ℝ) := (advectionRun width velocity firstOrder (ssprk3Tableau 1) time dt u).get
    ∑ c, width c * |step u c - step v c| ≤ ∑ c, width c * |u c - v c| :=
  weightedL1_nonexpansion width positive _
    (advectionSSPRK3_firstOrder_monotone width velocity time dt positive forward cfl)
    (by
      intro state
      rw [advectionRun, periodicRun_get]
      exact weightedAmount_ssprk3 width (Instances.advection velocity) rfl rfl LinearMap.id _
        (advectionStep_weightedAmount width velocity firstOrder time dt positive) state) u v

theorem advectionSSPRK2_firstOrder_constants (time dt value : ℝ) :
    (advectionRun width velocity firstOrder (ssprk2Tableau 1) time dt (fun _ => value)).get = fun _ => value := by
  rw [advectionRun, periodicRun_get]
  exact ssprk2_fixedPoint width (Instances.advection velocity) rfl rfl _ _
    (advectionStep_firstOrder_constants width velocity time dt value)

theorem advectionSSPRK3_firstOrder_constants (time dt value : ℝ) :
    (advectionRun width velocity firstOrder (ssprk3Tableau 1) time dt (fun _ => value)).get = fun _ => value := by
  rw [advectionRun, periodicRun_get]
  exact ssprk3_fixedPoint width (Instances.advection velocity) rfl rfl _ _
    (advectionStep_firstOrder_constants width velocity time dt value)

theorem advectionSSPRK2_firstOrder_bounds (time dt : ℝ) (positive : ∀ c, 0 < width c)
    (forward : 0 ≤ dt) (cfl : ∀ c, dt * |velocity| ≤ width c) {lo hi : ℝ} {u : Fin n → ℝ}
    (bounds : ∀ c, lo ≤ u c ∧ u c ≤ hi) (c : Fin n) :
    lo ≤ (advectionRun width velocity firstOrder (ssprk2Tableau 1) time dt u).get c ∧
      (advectionRun width velocity firstOrder (ssprk2Tableau 1) time dt u).get c ≤ hi :=
  bounds_of_monotone (advectionSSPRK2_firstOrder_monotone width velocity time dt positive forward cfl)
    (advectionSSPRK2_firstOrder_constants width velocity time dt) bounds c

theorem advectionSSPRK3_firstOrder_bounds (time dt : ℝ) (positive : ∀ c, 0 < width c)
    (forward : 0 ≤ dt) (cfl : ∀ c, dt * |velocity| ≤ width c) {lo hi : ℝ} {u : Fin n → ℝ}
    (bounds : ∀ c, lo ≤ u c ∧ u c ≤ hi) (c : Fin n) :
    lo ≤ (advectionRun width velocity firstOrder (ssprk3Tableau 1) time dt u).get c ∧
      (advectionRun width velocity firstOrder (ssprk3Tableau 1) time dt u).get c ≤ hi :=
  bounds_of_monotone (advectionSSPRK3_firstOrder_monotone width velocity time dt positive forward cfl)
    (advectionSSPRK3_firstOrder_constants width velocity time dt) bounds c

private theorem equalSpeedTail {n : Nat} (speed : ℝ) (faces : List (Fin n)) :
    ForIn.forIn (m := Except Nat) faces (speed, (0 : Nat))
      (fun face result => if result.1 < speed then pure (.yield (speed, face.val)) else pure (.yield result)) =
      .ok (speed, 0) := by
  induction faces with
  | nil => rfl
  | cons face rest ih =>
    simpa [List.forIn_cons] using ih

theorem advectionFaceSpeedMaximum {n : Nat} [NeZero n] (width : Fin n → ℝ) (velocity : ℝ)
    (pair : Fin n → ℝ × ℝ) :
    faceSpeedMaximum (m := mesh width 1) (Instances.advection velocity) (cellIndex width 1)
      (fun _ => true) pair = .ok (|velocity|, 0) := by
  cases n with
  | zero => exact (NeZero.ne (0 : Nat) rfl).elim
  | succ k =>
    unfold faceSpeedMaximum
    simp [mesh, cellIndex, ← Array.forIn_toList, Array.toList_ofFn, Instances.advection,
      not_lt.mpr (abs_nonneg velocity), Scalar.abs]
    by_cases zero : velocity = 0
    · simpa [zero] using equalSpeedTail 0 (List.ofFn (Fin.succ : Fin k → Fin (k + 1)))
    · simpa [zero] using equalSpeedTail |velocity| (List.ofFn (Fin.succ : Fin k → Fin (k + 1)))

end CFDLean.Exec.FV.Periodic1D
