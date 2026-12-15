import CFDLean.Exec.FV.Contracts.Multidimensional.EulerLineEnclosure

/-! Inspect the paired Euler line fallback and the margins of the selected states. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.FV1D CFDLean.Exec.E1.Interval
open Mesh2D (Values)

variable {p n : Nat}

def intervalEulerDecision (gamma : Eval p) (state : EulerState (Eval p)) : Except Refusal Bool :=
  thermodynamicBranch (state 0) (fun _ => pressure 1 Scalar.two gamma state)

def intervalEulerValid (gamma : Eval p) (state : EulerState (Eval p)) : Bool :=
  (intervalEulerDecision gamma state).toOption.getD false

noncomputable def realEulerValid (gamma : ℝ) (state : EulerState ℝ) : Bool :=
  decide (0 < state 0) && decide (0 < pressure 1 Scalar.two gamma state)

theorem intervalEulerDecision_sound {gamma : Eval p} {g : ℝ}
    {x : EulerState (Eval p)} {y : EulerState ℝ} {selected : Bool}
    (parameter : gamma.Fits g) (relation : EulerFits x y)
    (accepted : intervalEulerDecision gamma x = .ok selected) :
    selected = realEulerValid g y :=
  thermodynamicBranch_sound (relation 0) (conservedEulerPressure_fits parameter relation) accepted

def auditEulerPair (gamma : Eval p) (raw : EulerState (Eval p) × EulerState (Eval p)) : Except Refusal Bool := do
  let left ← intervalEulerDecision gamma raw.1
  if left then intervalEulerDecision gamma raw.2 else .ok false

/-- After an accepted owner audit the interval and real ordinary selections agree. -/
theorem auditEulerPair_sound {gamma : Eval p} {g : ℝ} {u : EulerState (Eval p)} {v : EulerState ℝ}
    {raw : EulerState (Eval p) × EulerState (Eval p)} {reference : EulerState ℝ × EulerState ℝ}
    {selected : Bool}
    (parameter : gamma.Fits g) (mean : EulerFits u v) (left : EulerFits raw.1 reference.1)
    (right : EulerFits raw.2 reference.2) (accepted : auditEulerPair gamma raw = .ok selected) :
    let l := selectEulerPair (intervalEulerValid gamma) u raw.1 raw.2
    let r := selectEulerPair (realEulerValid g) v reference.1 reference.2
    EulerFits l.1 r.1 ∧ EulerFits l.2 r.2 := by
  dsimp only
  cases hleft : intervalEulerDecision gamma raw.1 with
  | error msg => simp [auditEulerPair, hleft, bind, Except.bind] at accepted
  | ok success =>
    have h := intervalEulerDecision_sound parameter left hleft
    cases success
    · simpa only [selectEulerPair, intervalEulerValid, hleft, Except.toOption, Option.getD_some,
        ← h, Bool.false_and, Bool.false_eq_true, ite_false] using And.intro mean mean
    · have hright : intervalEulerDecision gamma raw.2 = .ok selected := by
        simpa [auditEulerPair, hleft, bind, Except.bind] using accepted
      have rightBranch := intervalEulerDecision_sound parameter right hright
      cases selected
      · simpa only [selectEulerPair, intervalEulerValid, hleft, hright, Except.toOption, Option.getD_some,
          ← h, ← rightBranch, Bool.true_and, Bool.false_eq_true, ite_false] using And.intro mean mean
      · simpa only [selectEulerPair, intervalEulerValid, hleft, hright, Except.toOption, Option.getD_some,
          ← h, ← rightBranch, Bool.true_and, ite_true] using And.intro left right

def auditEulerMargins (gamma : Eval p) (state : EulerState (Eval p)) : Except Refusal Unit :=
  checkThermodynamicMargins (state 0) (fun _ => pressure 1 Scalar.two gamma state)

theorem auditEulerMargins_sound {gamma : Eval p} {g : ℝ} {x : EulerState (Eval p)} {y : EulerState ℝ}
    (parameter : gamma.Fits g) (relation : EulerFits x y) (accepted : auditEulerMargins gamma x = .ok ()) :
    (eulerMargin : ℝ) ≤ y 0 ∧ (eulerMargin : ℝ) ≤ pressure 1 Scalar.two g y :=
  checkThermodynamicMargins_sound (relation 0) (conservedEulerPressure_fits parameter relation) accepted

def auditEulerLinePairs (gamma : Eval p) (raw : Values (EulerState (Eval p) × EulerState (Eval p)) n) :
    Except Refusal (Array Bool) :=
  auditEvery fun i => auditEulerPair gamma raw[i]

def auditEulerLineUsed (gamma : Eval p) (pairs : Values (EulerState (Eval p) × EulerState (Eval p)) n) :
    Except Refusal (Array Unit) :=
  auditEvery fun i => do
    auditEulerMargins gamma pairs[i].1
    auditEulerMargins gamma pairs[i].2

end CFDLean.Exec.FV.Contracts.Multidimensional
