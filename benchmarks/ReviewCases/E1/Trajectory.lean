import CFDLean.Exec.E1.Budget

/-! Experimental exact replay. The production E1 result remains a one-step certificate. -/
namespace ReviewCases.E1.Trajectory

open CFDLean.Exec CFDLean.Exec.E1 CFDLean.Exec.FV1D.Compatibility
open scoped CFDLean.Exec.E1

theorem cast_run (dx dt : ℚ) (n : Nat) (u : Array ℚ) :
    (run (uniformBurgersFirstOrder dx dt) n u).map (fun q : ℚ => (q : ℝ)) =
      run (uniformBurgersFirstOrder (dx : ℝ) (dt : ℝ)) n (u.map fun q : ℚ => (q : ℝ)) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [run, run, ih, cast_shared_step]

private def enclosed (budget : ℚ) (actual : Array Float) (ref : Array ℚ) : Bool :=
  decide (actual.size = ref.size) &&
    decide (∀ i : Fin ref.size,
      ((actual[i.val]?.bind value).any fun q => decide (|q - ref[i]| ≤ budget)) = true)

/-- Check the local E1 budgets and the accumulated discrepancy independently at every prefix. -/
def checkTrajectory (dx dt : Float) (u : Array Float) (n : Nat)
    (localBudget accumulatedBudget : ℚ) : Bool :=
  match value dx, value dt, u.mapM value with
  | some x, some t, some qs =>
    let machine := fun k => run (uniformBurgersFirstOrder dx dt) k u
    let ref := fun k => run (uniformBurgersFirstOrder x t) k qs
    decide (0 < u.size ∧ 0 < x ∧ 0 ≤ t ∧ 0 ≤ localBudget ∧ 0 ≤ accumulatedBudget) &&
      (decide (∀ k : Fin n, checkStep dx dt (machine k.val) localBudget = true) &&
       decide (∀ k : Fin (n+1), enclosed accumulatedBudget (machine k.val) (ref k.val) = true))
  | _, _, _ => false

theorem checkTrajectory_sound {dx dt : Float} {u : Array Float} {n : Nat}
    {localBudget accumulatedBudget x t : ℚ} {qs : Array ℚ}
    (accepted : checkTrajectory dx dt u n localBudget accumulatedBudget = true)
    (hx : value dx = some x) (ht : value dt = some t) (hu : u.mapM value = some qs) :
    (∀ k : Fin n, checkStep dx dt (run (uniformBurgersFirstOrder dx dt) k.val u) localBudget = true) ∧
      ∀ (k : Fin (n+1)) (i : Nat) (r : ℝ),
        (run (uniformBurgersFirstOrder (x : ℝ) (t : ℝ)) k.val (qs.map fun q : ℚ => (q : ℝ)))[i]? = some r →
        ∃ q : ℚ, ((run (uniformBurgersFirstOrder dx dt) k.val u)[i]?.bind value) = some q ∧
          |(q : ℝ) - r| ≤ (accumulatedBudget : ℝ) := by
  simp only [checkTrajectory, hx, ht, hu, Bool.and_eq_true, decide_eq_true_eq] at accepted
  refine ⟨accepted.2.1, ?_⟩
  intro k i r hr
  have h := accepted.2.2 k
  simp only [enclosed, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← cast_run, Array.getElem?_map] at hr
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨hi, rfl⟩ := getElem?_eq_some_iff.mp ha
  have hc := h.2 ⟨i, hi⟩
  cases hv : (run (uniformBurgersFirstOrder dx dt) k.val u)[i]?.bind value with
  | none => simp [hv] at hc
  | some q =>
    simp [hv] at hc
    exact ⟨q, rfl, by exact_mod_cast hc⟩

end ReviewCases.E1.Trajectory
