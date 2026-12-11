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

end CFDLean.Exec.E1.E1M
