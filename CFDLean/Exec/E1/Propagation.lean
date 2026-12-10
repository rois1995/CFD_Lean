import CFDLean.Exec.E1.PropagationChecker
import CFDLean.Exec.E1.SharedStep
import CFDLean.Exec.Refinement
import CFDLean.Schemes.Burgers.RusanovContraction

namespace CFDLean.Exec.E1

open CFDLean.Burgers.Rusanov CFDLean.Time Propagation
open scoped BigOperators

theorem distance_triangle {n : ℕ} (u v w : Fin n → ℝ) :
    l1Distance u w ≤ l1Distance u v + l1Distance v w := by
  unfold l1Distance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le (u i) (v i) (w i)

theorem distance_le_budget {n : ℕ} {u v : Fin n → ℝ} {b : ℝ}
    (h : ∀ i, |u i - v i| ≤ b) : l1Distance u v ≤ (n : ℝ) * b := by
  unfold l1Distance
  calc
    _ ≤ ∑ _ : Fin n, b := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The exact trajectory starts at the decoded initial state and retains the common box. -/
theorem propagation_bound {n : ℕ} [NeZero n] {dx dt A : ℝ} (hdx : 0 < dx)
    (hdt : 0 ≤ dt) (hA : 0 ≤ A) (hcfl : 4 * A * dt ≤ dx)
    (U : ℕ → Fin n → ℝ) (budget : ℕ → ℝ) (steps : ℕ)
    (box : ∀ k ≤ steps, U k ∈ Set.Icc (fun _ => -A) (fun _ => A))
    (localError : ∀ k < steps, ∀ i,
      |U (k+1) i - eulerStep (finGrid n) dx dt (U k) i| ≤ budget k)
    (k : ℕ) (hk : k ≤ steps) :
    dx * l1Distance (U k) ((eulerStep (finGrid n) dx dt)^[k] (U 0)) ≤
      (n : ℝ) * dx * ∑ j ∈ Finset.range k, budget j := by
  let H := eulerStep (finGrid n) dx dt
  have exactBox (j : ℕ) : H^[j] (U 0) ∈ Set.Icc (fun _ => -A) (fun _ => A) := by
    have hhalf : 2 * (dt * max |(-A)| |A|) ≤ dx := by
      simp only [abs_neg, abs_of_nonneg hA, max_self]
      nlinarith [mul_nonneg hA hdt]
    have initial : U 0 ∈ CFDLean.Scalar.FiniteVolume.boundedStates (-A) A := fun i =>
      ⟨(box 0 (Nat.zero_le _)).1 i, (box 0 (Nat.zero_le _)).2 i⟩
    have retained := SSP.iterate_mem H _ (eulerStep_mem _ _ _ _ _ hdx hdt hhalf) _ initial j
    exact ⟨fun i => (retained i).1, fun i => (retained i).2⟩
  change dx * l1Distance (U k) (H^[k] (U 0)) ≤ _
  induction k with
  | zero => simp [l1Distance]
  | succ k ih =>
    have hstep : k < steps := hk
    have hcontract := eulerStep_l1_contraction (finGrid n) hdx hdt hcfl
      (box k hstep.le) (exactBox k)
    change l1Distance (H (U k)) (H (H^[k] (U 0))) ≤ _ at hcontract
    have localBound : l1Distance (U (k+1)) (H (U k)) ≤ (n : ℝ) * budget k :=
      distance_le_budget (localError k hstep)
    have hadd : l1Distance (U (k+1)) (H (H^[k] (U 0))) ≤
        (n : ℝ) * budget k + l1Distance (H (U k)) (H (H^[k] (U 0))) := by
      calc
        _ ≤ l1Distance (U (k+1)) (H (U k)) + l1Distance (H (U k)) (H (H^[k] (U 0))) :=
          distance_triangle (U (k+1)) (H (U k)) (H (H^[k] (U 0)))
        _ ≤ _ := add_le_add_left localBound _
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    calc
      _ ≤ dx * ((n : ℝ) * budget k + l1Distance (H (U k)) (H (H^[k] (U 0)))) :=
        mul_le_mul_of_nonneg_left hadd hdx.le
      _ = dx * l1Distance (H (U k)) (H (H^[k] (U 0))) + (n : ℝ) * dx * budget k := by ring
      _ ≤ (n : ℝ) * dx * (∑ j ∈ Finset.range k, budget j) + (n : ℝ) * dx * budget k :=
        add_le_add_left ((mul_le_mul_of_nonneg_left hcontract hdx.le).trans (ih hstep.le)) _
      _ = _ := by ring

/-- A weighted L¹ budget gives a cell budget after division by the positive cell width. -/
theorem cell_error_le {n : ℕ} {dx bound : ℝ} (hdx : 0 < dx) {u v : Fin n → ℝ}
    (h : dx * l1Distance u v ≤ bound) (i : Fin n) : |u i - v i| ≤ bound / dx := by
  apply (le_div_iff₀ hdx).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ => abs_nonneg (u j - v j)) (Finset.mem_univ i)) hdx.le).trans h

private theorem decoded_list_entry {xs : List Float} {qs : List ℚ}
    (h : xs.mapM value = some qs) (i : ℕ) : xs[i]?.bind value = qs[i]? := by
  induction xs generalizing qs i with
  | nil =>
    simp at h
    subst qs
    simp
  | cons x xs ih =>
    cases hx : value x with
    | none => simp [List.mapM_cons, hx] at h
    | some q =>
      cases ht : xs.mapM value with
      | none => simp [List.mapM_cons, hx, ht] at h
      | some rest =>
        simp [List.mapM_cons, hx, ht] at h
        subst qs
        cases i with
        | zero => simp [hx]
        | succ i => exact ih ht i

theorem decoded_entry {state : Array Float} {qs : Array ℚ}
    (h : state.mapM value = some qs) (i : ℕ) : state[i]?.bind value = qs[i]? := by
  have ht : state.toList.mapM value = some qs.toList := by
    rw [← Array.toList_mapM, h]
    rfl
  simpa using decoded_list_entry ht i

theorem toBits_injective : Function.Injective Float.toBits := by
  intro x y h
  rcases x with ⟨⟨x, hx⟩⟩
  rcases y with ⟨⟨y, hy⟩⟩
  change x = y at h
  subst y
  rfl

theorem stateOK_sound {A : ℚ} {n : ℕ} {state : Array Float}
    (h : stateOK A n state = true) :
    ∃ qs, state.mapM value = some qs ∧ qs.size = n ∧ ∀ i : Fin n, |qs[i.val]!| ≤ A := by
  cases hq : state.mapM value with
  | none => simp [stateOK, hq] at h
  | some qs =>
    simp [stateOK, hq] at h
    exact ⟨qs, rfl, h.2⟩

theorem prefixBounds_get {dx : ℚ} {n : ℕ} {budgets : Array ℚ}
    (k : ℕ) (hk : k ≤ budgets.size) :
    ∃ b, (prefixBounds dx n budgets)[k]? = some b ∧
      (b : ℝ) = (n : ℝ) * (dx : ℝ) * ∑ j ∈ Finset.range k, (budgets[j]! : ℝ) := by
  induction k with
  | zero => exact ⟨0, by simp [prefixBounds], by simp⟩
  | succ k ih =>
    have hk' : k < budgets.size := hk
    obtain ⟨b, hb, hc⟩ := ih hk'.le
    have hget : budgets.toList[k]? = some budgets[k] := by
      simp [getElem?_pos, hk']
    refine ⟨b + (n : ℚ) * dx * budgets[k], ?_, ?_⟩
    · unfold prefixBounds at hb ⊢
      rw [List.getElem?_succ_scanl, hb, hget]
      rfl
    · simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Finset.sum_range_succ,
        getElem!_pos budgets k hk', hc]
      ring

open FV1D.Compatibility in
/-- Successful checking binds every decoded prefix to the returned arithmetic enclosure. -/
theorem checkPropagation_sound {dx dt A : Float} {states : Array (Array Float)}
    {budgets : Array ℚ} {bounds : List ℚ}
    (accepted : checkPropagation dx dt A states budgets = some bounds) :
    ∃ (x t a : ℚ), value dx = some x ∧ value dt = some t ∧ value A = some a ∧
      (0 < x ∧ 0 ≤ t ∧ 0 ≤ a ∧ 4*a*t ≤ x) ∧
      states.size = budgets.size + 1 ∧
      ∃ (nonzero : NeZero (states[0]?.getD #[]).size) (U : ℕ → Fin (states[0]?.getD #[]).size → ℝ),
        letI := nonzero
        ∀ k ≤ budgets.size, ∃ (qs : Array ℚ) (b : ℚ),
          (states[k]?.getD #[]).mapM value = some qs ∧ Represents (qs.map fun q : ℚ => (q : ℝ)) (U k) ∧
          bounds[k]? = some b ∧
          (b : ℝ) = ((states[0]?.getD #[]).size : ℝ) * (x : ℝ) * ∑ j ∈ Finset.range k, (budgets[j]! : ℝ) ∧
          (x : ℝ) * l1Distance (U k)
            ((eulerStep (finGrid (states[0]?.getD #[]).size) (x : ℝ) (t : ℝ))^[k] (U 0)) ≤ (b : ℝ) := by
  cases hx : value dx with
  | none => simp [checkPropagation, checkPropagationWith, hx] at accepted
  | some x =>
    cases ht : value dt with
    | none => simp [checkPropagation, checkPropagationWith, hx, ht] at accepted
    | some t =>
      cases ha : value A with
      | none => simp [checkPropagation, checkPropagationWith, hx, ht, ha] at accepted
      | some a =>
        simp only [checkPropagation, checkPropagationWith, hx, ht, ha, Bool.and_eq_true,
          decide_eq_true_eq] at accepted
        split at accepted
        next h =>
          have hsize := h.1.1.2.1
          have hp := h.1.1.2.2
          let n := (states[0]?.getD #[]).size
          have hn : 0 < n := h.1.1.1
          let : NeZero n := ⟨hn.ne'⟩
          have decoded (k : ℕ) (hk : k ≤ budgets.size) :
              ∃ qs, (states[k]?.getD #[]).mapM value = some qs ∧ qs.size = n ∧ ∀ i : Fin n, |qs[i.val]!| ≤ a := by
            have htrace : k < states.size := by omega
            have hs := stateOK_sound (h.1.2 ⟨k, htrace⟩)
            simpa only [getElem?_pos states k htrace, Option.getD_some, Fin.getElem_fin] using hs
          let Q (k : ℕ) := ((states[k]?.getD #[]).mapM value).getD #[]
          let U (k : ℕ) (i : Fin n) : ℝ := (Q k)[i.val]!
          have facts (k : ℕ) (hk : k ≤ budgets.size) :
              (states[k]?.getD #[]).mapM value = some (Q k) ∧
                (Q k).size = n ∧ ∀ i : Fin n, |(Q k)[i.val]!| ≤ a := by
            obtain ⟨q, hq, hs, hb⟩ := decoded k hk
            simpa [Q, hq] using And.intro hs hb
          have rep (k : ℕ) (hk : k ≤ budgets.size) :
              Represents ((Q k).map fun q : ℚ => (q : ℝ)) (U k) := by
            have hs := (facts k hk).2.1
            refine ⟨by simpa using hs, fun i => ?_⟩
            have hi : i.val < (Q k).size := by rw [hs]; exact i.isLt
            simp only [Array.getElem_map, U, getElem!_pos (Q k) i.val hi]
          have box (k : ℕ) (hk : k ≤ budgets.size) :
              U k ∈ Set.Icc (fun _ => -(a : ℝ)) (fun _ => (a : ℝ)) := by
            have within (i : Fin n) : |U k i| ≤ (a : ℝ) := by
              change |((Q k)[i.val]! : ℝ)| ≤ (a : ℝ)
              exact_mod_cast (facts k hk).2.2 i
            exact ⟨fun i => (abs_le.mp (within i)).1, fun i => (abs_le.mp (within i)).2⟩
          have localError (k : ℕ) (hk : k < budgets.size) (i : Fin n) :
              |U (k+1) i - eulerStep (finGrid n) (x : ℝ) (t : ℝ) (U k) i| ≤ (budgets[k]! : ℝ) := by
            have hs := h.2 ⟨k, hk⟩
            simp only [stepOK, stepOKWith, Bool.and_eq_true, decide_eq_true_eq, Fin.getElem_fin] at hs
            have hwords := (Array.map_inj_right (fun _ _ hw => toBits_injective hw)).mp hs.1
            have href := uniformBurgersFirstOrder_refines (x : ℝ) (t : ℝ) (rep k hk.le)
            have hi : i.val < (uniformBurgersFirstOrder (x : ℝ) (t : ℝ) ((Q k).map fun q : ℚ => (q : ℝ))).size := by
              rw [href.1]
              exact i.isLt
            have hget : (uniformBurgersFirstOrder (x : ℝ) (t : ℝ) ((Q k).map fun q : ℚ => (q : ℝ)))[i.val]? =
                some (eulerStep (finGrid n) (x : ℝ) (t : ℝ) (U k) i) :=
              getElem?_eq_some_iff.mpr ⟨hi, href.getElem_eq i.val hi i rfl⟩
            obtain ⟨q, hq, herr⟩ := real_shared_cell_bound hs.2 hx ht (facts k hk.le).1 _ _ hget
            rw [← hwords, decoded_entry (facts (k+1) hk).1] at hq
            have hindex : i.val < (Q (k+1)).size := by
              rw [(facts (k+1) hk).2.1]
              exact i.isLt
            rw [getElem?_pos (Q (k+1)) i.val hindex] at hq
            cases hq
            simpa [U, getElem!_pos, hk, hindex] using herr
          refine ⟨x, t, a, rfl, rfl, rfl, hp, hsize, ‹NeZero n›, U, ?_⟩
          intro k hk
          cases accepted
          obtain ⟨b, hb, hb_eq⟩ := prefixBounds_get (dx := x) (n := n) k hk
          refine ⟨Q k, b, (facts k hk).1, rep k hk, hb, hb_eq, ?_⟩
          rw [hb_eq]
          exact propagation_bound (by exact_mod_cast hp.1) (by exact_mod_cast hp.2.1)
            (by exact_mod_cast hp.2.2.1) (by exact_mod_cast hp.2.2.2) U
            (fun j => (budgets[j]! : ℝ)) budgets.size box localError k hk
        next => simp at accepted

end CFDLean.Exec.E1
