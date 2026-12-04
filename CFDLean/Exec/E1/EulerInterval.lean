import CFDLean.Exec.E1.IntervalLimiter
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt

/-! Audited interval evaluation of the first-order uniform Euler kernel. -/

namespace CFDLean.Exec.E1.Interval

/-- Check the proposed square-root endpoints using only rational arithmetic. -/
def checkedSqrt (p : Nat) (x : Dyadic) (lo hi : ℚ) : Result :=
  if 0 ≤ lo ∧ lo ≤ hi ∧ lo ^ 2 ≤ x.lo ∧ x.hi ≤ hi ^ 2 then
    round p lo hi
  else .error .invalidParameters

theorem checkedSqrt_encloses (p : Nat) (x : Dyadic) (lo hi : ℚ) {v : ℝ} (hv : x.Contains v) :
    Encloses (checkedSqrt p x lo hi) (Real.sqrt v) := by
  unfold checkedSqrt
  split
  next h =>
    obtain ⟨hl, hlu, hlow, hhigh⟩ := h
    have low : (lo : ℝ) ^ 2 ≤ v := (by exact_mod_cast hlow : (lo : ℝ) ^ 2 ≤ (x.lo : ℝ)).trans hv.1
    have high : v ≤ (hi : ℝ) ^ 2 := hv.2.trans (by exact_mod_cast hhigh)
    have nonneg : 0 ≤ v := (sq_nonneg (lo : ℝ)).trans low
    apply round_encloses p
    · exact (Real.le_sqrt (by exact_mod_cast hl) nonneg).2 low
    · exact Real.sqrt_le_iff.2 ⟨by exact_mod_cast hl.trans hlu, high⟩
  · trivial

/-- The integer root proposes endpoints. The exact post-check establishes inclusion. -/
def sqrtInterval (p : Nat) (x : Dyadic) : Result :=
  if x.lo < 0 then .error .invalidParameters
  else
    let scale : ℚ := 2 ^ p
    let high := x.hi * scale ^ 2
    let loNum := Nat.sqrt (⌊x.lo * scale ^ 2⌋ : ℤ).toNat
    let hiNum := Nat.sqrt (⌊high⌋ : ℤ).toNat
    let upper := if (hiNum : ℚ) ^ 2 = high then hiNum else hiNum + 1
    checkedSqrt p x ((loNum : ℚ) / scale) ((upper : ℚ) / scale)

theorem sqrtInterval_encloses (p : Nat) {x : Dyadic} {v : ℝ} (hv : x.Contains v) :
    Encloses (sqrtInterval p x) (Real.sqrt v) := by
  unfold sqrtInterval
  split
  · trivial
  · exact checkedSqrt_encloses p x _ _ hv

def evalSqrt {p : Nat} (x : Eval p) : Eval p := ⟨x.result.bind (sqrtInterval p)⟩

theorem evalSqrt_fits {p : Nat} {x : Eval p} {v : ℝ} (hv : x.Fits v) :
    (evalSqrt x).Fits (Real.sqrt v) := by
  rcases x with ⟨e | x⟩
  · trivial
  · exact sqrtInterval_encloses p hv

end CFDLean.Exec.E1.Interval
