import CFDLean.Exec.E1.IntervalScalar

/-! Outward re-expression of inherited interval data at a higher precision. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open CFDLean.Exec.E1.Interval

def promoteDyadic (precision : Nat) (box : E1.Interval.Dyadic) : Result :=
  if box.precision ≤ precision then round precision box.lo box.hi else .error .invalidParameters

theorem promoteDyadic_preservesFits {precision : Nat} {box new : E1.Interval.Dyadic}
    {reference : ℝ} (held : box.Contains reference) (promoted : promoteDyadic precision box = .ok new) :
    new.Contains reference := by
  by_cases order : box.precision ≤ precision
  · have rounded : round precision box.lo box.hi = .ok new := by
      simpa only [promoteDyadic, order, ite_true] using promoted
    have fit := round_encloses precision held.1 held.2
    simpa only [rounded, Encloses] using fit
  · simp [promoteDyadic, order] at promoted

def promoteValue {p : Nat} (precision : Nat) (old : Eval p) : Except Failure (Eval precision) := do
  let box ← old.result
  let promoted ← promoteDyadic precision box
  return ⟨.ok promoted⟩

def promoteFrame {p : Nat} (precision : Nat) (old : Array (Eval p)) :
    Except Failure (Array (Eval precision)) :=
  old.mapM (promoteValue precision)

theorem promoteValue_sound {p precision : Nat} {old : Eval p} {new : Eval precision}
    {reference : ℝ} (held : old.Fits reference)
    (accepted : promoteValue precision old = .ok new) : new.Fits reference := by
  unfold promoteValue at accepted
  cases h : old.result with
  | error problem => simp [h, bind, Except.bind] at accepted
  | ok box =>
    cases upgraded : promoteDyadic precision box with
    | error problem => simp [h, upgraded, bind, Except.bind] at accepted
    | ok promoted =>
      simp [h, upgraded, bind, Except.bind, pure, Except.pure] at accepted
      subst new
      exact promoteDyadic_preservesFits (by simpa [Eval.Fits, h, Encloses] using held) upgraded

theorem promoteFrame_sound {p precision : Nat} {old : Array (Eval p)} {new : Array (Eval precision)}
    {exact : Array ℝ} (held : EvalArray old exact) (accepted : promoteFrame precision old = .ok new) :
    EvalArray new exact := by
  have mapped := mapM_sound accepted
  refine ⟨mapped.size_eq.symm.trans held.size_eq, ?_⟩
  intro i hn he
  have ho : i < old.size := mapped.size_eq.symm ▸ hn
  exact promoteValue_sound (held.cell i ho he) (mapped.cell i ho hn)

end CFDLean.Exec.FV.Contracts.LongHorizon
