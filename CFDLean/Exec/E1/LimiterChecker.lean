import CFDLean.Exec.E1.Limiter
import CFDLean.Exec.E1.Propagation

namespace CFDLean.Exec.E1.E1M

open CFDLean.Exec

/-- Reproduces E1's private `within` for one E1M cell and its rational reference. -/
def withinBudget (budget ref : ℚ) (observed : Option Float) : Bool :=
  (observed.bind value).any fun q => decide (|q - ref| ≤ budget)

/-- Reproduces E1's private `compareStep` for the supplied observation and E1M reference. -/
def compareCells (budget : ℚ) (observed : Array Float) (ref : Array ℚ) : Bool :=
  decide (observed.size = ref.size) &&
    decide (∀ i : Fin ref.size, withinBudget budget ref[i] observed[i.val]? = true)

/-- The E1 cell-comparison argument gives finite cells and their real bounds. -/
theorem compareCells_sound {budget : ℚ} {observed : Array Float} {ref : Array ℚ}
    (accepted : compareCells budget observed ref = true) :
    observed.size = ref.size ∧ ∀ i : Fin ref.size, ∃ q : ℚ,
      observed[i.val]?.bind value = some q ∧ |(q : ℝ) - (ref[i] : ℝ)| ≤ (budget : ℝ) := by
  simp only [compareCells, Bool.and_eq_true, decide_eq_true_eq] at accepted
  refine ⟨accepted.1, fun i => ?_⟩
  have within := accepted.2 i
  cases hq : observed[i.val]?.bind value with
  | none => simp [withinBudget, hq] at within
  | some q =>
    simp [withinBudget, hq] at within
    exact ⟨q, rfl, by exact_mod_cast within⟩

/-- Check the observed limiter step against an independent absolute per-cell budget. -/
def checkLimiterStep (L : Limiter) (dx dt : Float) (old observed : Array Float) (budget : ℚ) : Bool :=
  match value dx, value dt, old.mapM value with
  | some x, some t, some qs =>
    decide (0 < old.size ∧ 0 < x ∧ 0 ≤ t ∧ 0 ≤ budget) &&
      decide (observed.map Float.toBits = (limiterEulerStepArray L dx dt old).map Float.toBits) &&
      compareCells budget observed (limiterEulerStepArray L x t qs)
  | _, _, _ => false

/-- Accepted words are the logical Float step and are within budget of the real step at every cell. -/
theorem checkLimiterStep_sound {L : Limiter} {dx dt : Float} {old observed : Array Float} {budget : ℚ}
    (accepted : checkLimiterStep L dx dt old observed budget = true) :
    ∃ (x t : ℚ) (qs : Array ℚ),
      value dx = some x ∧ value dt = some t ∧ old.mapM value = some qs ∧
      (0 < old.size ∧ 0 < x ∧ 0 ≤ t ∧ 0 ≤ budget) ∧ observed.size = old.size ∧
      observed = limiterEulerStepArray L dx dt old ∧
      ∀ i : Fin old.size, ∃ (q : ℚ) (r : ℝ),
        observed[i.val]?.bind value = some q ∧
        (limiterEulerStepArray L (x : ℝ) (t : ℝ) (qs.map fun y : ℚ => (y : ℝ)))[i.val]? = some r ∧
        |(q : ℝ) - r| ≤ (budget : ℝ) := by
  cases hx : value dx with
  | none => simp [checkLimiterStep, hx] at accepted
  | some x =>
    cases ht : value dt with
    | none => simp [checkLimiterStep, hx, ht] at accepted
    | some t =>
      cases hu : old.mapM value with
      | none => simp [checkLimiterStep, hx, ht, hu] at accepted
      | some qs =>
        simp only [checkLimiterStep, hx, ht, hu, Bool.and_eq_true, decide_eq_true_eq] at accepted
        obtain ⟨⟨domain, words⟩, comparison⟩ := accepted
        have output := (Array.map_inj_right (fun _ _ h => toBits_injective h)).mp words
        have size : observed.size = old.size := by simp [output, limiterEulerStepArray]
        obtain ⟨refSize, cells⟩ := compareCells_sound comparison
        refine ⟨x, t, qs, rfl, rfl, rfl, domain, size, output, fun i => ?_⟩
        let ref := limiterEulerStepArray L x t qs
        let j : Fin ref.size := ⟨i.val, (refSize.symm.trans size).symm ▸ i.isLt⟩
        obtain ⟨q, hq, error⟩ := cells j
        refine ⟨q, (ref[j] : ℝ), hq, ?_, error⟩
        rw [← cast_limiterEulerStepArray]
        simp [ref, j, getElem?_pos]

end CFDLean.Exec.E1.E1M
