import CFDLean.Exec.FV.Contracts.Multidimensional.Checks

/-! Separate positivity decisions for an ordinary Euler route from qualification margins. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.E1.Interval

variable {p : Nat}

def positiveBranch (value : Eval p) : Except Refusal Bool := do
  let d ← value.result.mapError .interval
  match positive d with
  | .yes => .ok true
  | .no => .ok false
  | .undecided => .error .ambiguousAdmissibility

theorem positiveBranch_sound {box : Eval p} {real : ℝ} {selected : Bool}
    (fit : box.Fits real) (success : positiveBranch box = .ok selected) :
    selected = decide (0 < real) := by
  cases h : box.result with
  | error msg => simp [positiveBranch, h, Except.mapError, bind, Except.bind] at success
  | ok d =>
    have inside : d.Contains real := by simpa [Eval.Fits, h, Encloses] using fit
    have sound := positive_sound inside
    cases decision : positive d <;>
      simp only [positiveBranch, h, Except.mapError, bind, Except.bind, decision, Except.ok.injEq] at success
    · simp [← success, show 0 < real by simpa only [decision] using sound]
    · simp [← success, show ¬ 0 < real by simpa only [decision] using sound]
    · cases success

/-- Decide density first. A nonpositive density rejects the raw state before its pressure is read. -/
def thermodynamicBranch (density : Eval p) (pressure : Unit → Eval p) : Except Refusal Bool := do
  let positive ← positiveBranch density
  if positive then positiveBranch (pressure ()) else .ok false

theorem thermodynamicBranch_sound {density : Eval p} {pressure : Unit → Eval p} {rho gasPressure : ℝ}
    (densityFit : density.Fits rho) (pressureFit : (pressure ()).Fits gasPressure)
    {selected : Bool} (success : thermodynamicBranch density pressure = .ok selected) :
    selected = (decide (0 < rho) && decide (0 < gasPressure)) := by
  cases hDensity : positiveBranch density with
  | error msg => simp [thermodynamicBranch, hDensity, bind, Except.bind] at success
  | ok decision =>
    have density := positiveBranch_sound densityFit hDensity
    cases decision
    · have hFalse : false = selected := by simpa [thermodynamicBranch, hDensity, bind, Except.bind] using success
      simp [hFalse.symm, ← density]
    · have hChecked : positiveBranch (pressure ()) = .ok selected := by
        simpa [thermodynamicBranch, hDensity, bind, Except.bind] using success
      simp [← density, positiveBranch_sound pressureFit hChecked]

private def checkMargin (reason : Refusal) (value : Eval p) : Except Refusal Unit := do
  let interval ← value.result.mapError .interval
  if eulerMargin ≤ interval.lo then return () else throw reason

private theorem checkMargin_sound {reason : Refusal} {value : Eval p} {reference : ℝ}
    (fit : value.Fits reference) (success : checkMargin reason value = .ok ()) :
    (eulerMargin : ℝ) ≤ reference := by
  cases h : value.result with
  | error msg => simp [checkMargin, h, Except.mapError, bind, Except.bind] at success
  | ok d =>
    have box : d.Contains reference := by simpa [Eval.Fits, h, Encloses] using fit
    have bound : eulerMargin ≤ d.lo := by
      by_contra refused
      simp [checkMargin, h, refused, Except.mapError, bind, Except.bind, throw] at success
    exact (Rat.cast_le.mpr bound).trans box.1

/-- The used state must establish both lower margins, with a distinct refusal for each. -/
def checkThermodynamicMargins (density : Eval p) (pressure : Unit → Eval p) : Except Refusal Unit := do
  checkMargin .densityMargin density
  checkMargin .pressureMargin (pressure ())

theorem checkThermodynamicMargins_sound {density : Eval p} {pressure : Unit → Eval p} {rho gasPressure : ℝ}
    (densityFit : density.Fits rho) (pressureFit : (pressure ()).Fits gasPressure)
    (success : checkThermodynamicMargins density pressure = .ok ()) :
    (eulerMargin : ℝ) ≤ rho ∧ (eulerMargin : ℝ) ≤ gasPressure := by
  cases h : checkMargin .densityMargin density with
  | error msg => simp [checkThermodynamicMargins, h, bind, Except.bind] at success
  | ok checked =>
    exact ⟨checkMargin_sound densityFit (by cases checked; exact h),
      checkMargin_sound pressureFit (by simpa [checkThermodynamicMargins, h, bind, Except.bind] using success)⟩

end CFDLean.Exec.FV.Contracts.Multidimensional
