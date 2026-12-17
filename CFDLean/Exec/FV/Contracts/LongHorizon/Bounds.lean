import CFDLean.Exec.E1.IntervalTrajectory

/-! Two-sided classifications for native trajectory discrepancies. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open CFDLean.Exec.E1.Interval

inductive Decision where
  | accepted
  | rejected
  | inconclusive
  deriving DecidableEq, Repr

structure Bounds where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

def Bounds.Contains (bounds : Bounds) (value : ℝ) : Prop :=
  (bounds.lower : ℝ) ≤ value ∧ value ≤ (bounds.upper : ℝ)

def classifyUpper (bounds : Bounds) (limit : ℚ) : Decision :=
  if bounds.upper ≤ limit then .accepted
  else if limit < bounds.lower then .rejected
  else .inconclusive

def classifyLower (bounds : Bounds) (limit : ℚ) : Decision :=
  classifyUpper ⟨-bounds.upper, -bounds.lower⟩ (-limit)

theorem classifyUpper_accepted {bounds : Bounds} {limit : ℚ}
    (accepted : classifyUpper bounds limit = .accepted) : bounds.upper ≤ limit := by
  by_contra outside
  simp only [classifyUpper, outside, ite_false] at accepted
  split at accepted <;> contradiction

theorem classifyInterval_sound {bounds : Bounds} {value : ℝ} {limit : ℚ}
    (inside : bounds.Contains value) :
    (classifyUpper bounds limit = .accepted → value ≤ (limit : ℝ)) ∧
    (classifyUpper bounds limit = .rejected → (limit : ℝ) < value) := by
  constructor
  · intro accepted
    exact inside.2.trans (Rat.cast_le.mpr (classifyUpper_accepted accepted))
  · intro rejected
    have cap : limit < bounds.lower := by
      by_contra outside
      simp only [classifyUpper, outside, ite_false] at rejected
      split at rejected <;> contradiction
    exact lt_of_lt_of_le (Rat.cast_lt.mpr cap) inside.1

theorem classifyLower_sound {bounds : Bounds} {value : ℝ} {limit : ℚ}
    (inside : bounds.Contains value) :
    (classifyLower bounds limit = .accepted → (limit : ℝ) ≤ value) ∧
    (classifyLower bounds limit = .rejected → value < (limit : ℝ)) := by
  have negated : (Bounds.mk (-bounds.upper) (-bounds.lower)).Contains (-value) := by
    exact ⟨by simpa using neg_le_neg inside.2, by simpa using neg_le_neg inside.1⟩
  obtain ⟨yes, no⟩ := classifyInterval_sound (limit := -limit) negated
  constructor
  · intro accepted
    have h := yes accepted
    simpa using h
  · intro rejected
    have h := no rejected
    simpa using h

/-- Distance from a decoded native number to any state in an enclosure. -/
def discrepancy (word : ℚ) (box : E1.Interval.Dyadic) : Bounds :=
  let fromLower := word - box.lo
  let fromUpper := word - box.hi
  ⟨max 0 (max (-fromLower) fromUpper), max |fromLower| |fromUpper|⟩

private theorem discrepancy_eq (word : ℚ) (box : E1.Interval.Dyadic) :
    discrepancy word box = ⟨max 0 (max (box.lo - word) (word - box.hi)), cellBound word box⟩ := by
  simp [discrepancy, cellBound, neg_sub]

theorem discrepancy_sound {word : ℚ} {box : E1.Interval.Dyadic} {value : ℝ}
    (inside : box.Contains value) : (discrepancy word box).Contains |(word : ℝ) - value| := by
  rw [discrepancy_eq]
  refine ⟨?_, cell_error_le inside⟩
  simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, max_le_iff]
  have left : value - (word : ℝ) ≤ |(word : ℝ) - value| := by
    simpa only [neg_sub] using neg_le_abs ((word : ℝ) - value)
  exact ⟨abs_nonneg _, (sub_le_sub_right inside.1 _).trans left,
    (sub_le_sub_left inside.2 _).trans (le_abs_self _)⟩

/-- Sum words componentwise. Use the same nonnegative volume on each entry
of a uniform control-volume grid. -/
def weightedDiscrepancy (volume : ℚ) (terms : List (ℚ × E1.Interval.Dyadic)) : Bounds :=
  ⟨volume * (terms.map fun (word, box) => (discrepancy word box).lower).sum,
    volume * (terms.map fun (word, box) => (discrepancy word box).upper).sum⟩

private theorem sum_discrepancies_sound {terms : List (ℚ × E1.Interval.Dyadic)} {values : List ℝ}
    (inside : List.Forall₂ (fun term value => term.2.Contains value) terms values) :
    (((terms.map fun (word, box) => (discrepancy word box).lower).sum : ℚ) : ℝ) ≤
      (terms.zipWith (fun term value => |(term.1 : ℝ) - value|) values).sum ∧
    (terms.zipWith (fun term value => |(term.1 : ℝ) - value|) values).sum ≤
      (((terms.map fun (word, box) => (discrepancy word box).upper).sum : ℚ) : ℝ) := by
  induction inside with
  | nil => simp
  | @cons term value terms values h _ rest =>
    obtain ⟨lower, upper⟩ := discrepancy_sound h
    simpa only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, Rat.cast_add] using
      And.intro (add_le_add lower rest.1) (add_le_add upper rest.2)

theorem weightedDiscrepancy_sound {volume : ℚ} {terms : List (ℚ × E1.Interval.Dyadic)} {values : List ℝ}
    (nonnegative : 0 ≤ volume)
    (inside : List.Forall₂ (fun term value => term.2.Contains value) terms values) :
    (weightedDiscrepancy volume terms).Contains
      ((volume : ℝ) * (terms.zipWith (fun term value => |(term.1 : ℝ) - value|) values).sum) := by
  obtain ⟨lower, upper⟩ := sum_discrepancies_sound inside
  have volume_ge : 0 ≤ (volume : ℝ) := Rat.cast_nonneg.mpr nonnegative
  simpa only [weightedDiscrepancy, Bounds.Contains, Rat.cast_mul] using
    And.intro (mul_le_mul_of_nonneg_left lower volume_ge) (mul_le_mul_of_nonneg_left upper volume_ge)

example : classifyUpper ⟨1, 2⟩ 2 = .accepted := by decide
example : classifyUpper ⟨1, 2⟩ 0 = .rejected := by decide
example : classifyUpper ⟨1, 3⟩ 2 = .inconclusive := by decide
example : classifyLower ⟨1, 2⟩ 1 = .accepted := by decide
example : classifyLower ⟨1, 2⟩ 3 = .rejected := by decide

end CFDLean.Exec.FV.Contracts.LongHorizon
