import CFDLean.Exec.FV.Contracts.LongHorizon.Bounds
import CFDLean.Exec.FV.Contracts.Multidimensional.Checks

/-! Bound a complete native frame using its decoded words and the real stage enclosure. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open CFDLean.Exec.E1.Interval
open Multidimensional (SlotBounds)

def maxBounds (left right : Bounds) : Bounds :=
  ⟨max left.lower right.lower, max left.upper right.upper⟩

theorem maxBounds_sound {left right : Bounds} {x y : ℝ}
    (hx : left.Contains x) (hy : right.Contains y) :
    (maxBounds left right).Contains (max x y) := by
  simpa only [maxBounds, Bounds.Contains, Rat.cast_max] using
    And.intro (max_le_max hx.1 hy.1) (max_le_max hx.2 hy.2)

def maximumDiscrepancy (terms : List (ℚ × E1.Interval.Dyadic)) : Bounds :=
  terms.foldr (fun (word, box) rest => maxBounds (discrepancy word box) rest) ⟨0, 0⟩

theorem maximumDiscrepancy_sound {terms : List (ℚ × E1.Interval.Dyadic)} {values : List ℝ}
    (inside : List.Forall₂ (fun term value => term.2.Contains value) terms values) :
    (maximumDiscrepancy terms).Contains
      ((terms.zipWith (fun term value => |(term.1 : ℝ) - value|) values).foldr max 0) := by
  induction inside with
  | nil => simp [maximumDiscrepancy, Bounds.Contains]
  | cons h _ rest => exact maxBounds_sound (discrepancy_sound h) rest

structure FrameBounds where
  width : ℚ
  weightedL1 : Bounds
  componentError : Bounds
  deriving DecidableEq, Repr

def FrameBounds.legacySummary (bounds : FrameBounds) : SlotBounds :=
  ⟨bounds.width, bounds.weightedL1.upper, bounds.componentError.upper⟩

private def frameWidth (box : Array E1.Interval.Dyadic) : ℚ :=
  (0 :: box.toList.map (fun cell => cell.hi - cell.lo)).max (List.cons_ne_nil _ _)

private theorem frameWidth_sound (box : Array E1.Interval.Dyadic) (i : Nat) (inside : i < box.size) :
    box[i].hi - box[i].lo ≤ frameWidth box := by
  apply List.le_max_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨box[i], List.getElem_mem (by simpa using inside), rfl⟩

/-- Each cell discrepancy contributes to both frame summaries. -/
private def summarizeDiscrepancies (entries : List (ℚ × E1.Interval.Dyadic)) : Bounds × Bounds :=
  entries.foldr (fun (word, box) (total, peak) =>
    let delta := discrepancy word box
    (⟨delta.lower + total.lower, delta.upper + total.upper⟩, maxBounds delta peak)) (⟨0, 0⟩, ⟨0, 0⟩)

private theorem summarizeDiscrepancies_eq (entries : List (ℚ × E1.Interval.Dyadic)) :
    summarizeDiscrepancies entries =
      (⟨(entries.map fun (word, box) => (discrepancy word box).lower).sum,
        (entries.map fun (word, box) => (discrepancy word box).upper).sum⟩, maximumDiscrepancy entries) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    simp only [summarizeDiscrepancies, List.foldr_cons] at ih ⊢
    rw [ih]
    rfl

def computeFrameBounds {p : Nat} (volume : ℚ) (native : Array Float)
    (shadow : Array (Eval p)) : Except Failure FrameBounds := do
  let values ← native.mapM decode
  let box ← collect shadow
  unless values.size == box.size do throw .shape
  let (total, peak) := summarizeDiscrepancies (values.toList.zip box.toList)
  return ⟨frameWidth box, ⟨volume * total.lower, volume * total.upper⟩, peak⟩

private theorem enclosedEntries {values : Array ℚ} {box : Array E1.Interval.Dyadic}
    {real : Array ℝ} (shape : values.size = box.size) (held : Enclosed box real) :
    List.Forall₂ (fun term value => term.2.Contains value) (values.toList.zip box.toList) real.toList := by
  apply List.forall₂_iff_get.mpr
  constructor
  · simp [shape, held.size_eq]
  · intro i inside other
    have index : i < values.size ∧ i < box.size := by
      simpa only [List.length_zip, Array.length_toList, Nat.lt_min] using inside
    simpa only [List.get_eq_getElem, List.getElem_zip, Array.getElem_toList] using
      held.cell i index.2 (by simpa using other)

theorem computeFrameBounds_sound {p : Nat} {volume : ℚ} {native : Array Float}
    {shadow : Array (Eval p)} {real : Array ℝ} {out : FrameBounds}
    (nonnegative : 0 ≤ volume) (held : EvalArray shadow real)
    (accepted : computeFrameBounds volume native shadow = .ok out) :
    ∃ (values : Array ℚ) (box : Array E1.Interval.Dyadic),
      ArrayRel (fun nativeValue value => E1.value nativeValue = some value) native values ∧
      values.size = real.size ∧ Enclosed box real ∧
      (∀ i (inside : i < box.size), box[i].hi - box[i].lo ≤ out.width) ∧
      let errors := (values.toList.zip box.toList).zipWith
        (fun term value => |(term.1 : ℝ) - value|) real.toList
      out.weightedL1.Contains ((volume : ℝ) * errors.sum) ∧
        out.componentError.Contains (errors.foldr max 0) := by
  cases hNative : native.mapM decode with
  | error problem => simp [computeFrameBounds, hNative, bind, Except.bind] at accepted
  | ok values =>
    cases hShadow : collect shadow with
    | error problem => simp [computeFrameBounds, hNative, hShadow, bind, Except.bind] at accepted
    | ok box =>
      by_cases shape : values.size = box.size
      · simp [computeFrameBounds, hNative, hShadow, shape, bind, Except.bind, pure, Except.pure,
          summarizeDiscrepancies_eq] at accepted
        subst out
        have decoded := mapM_sound hNative
        have enclosure := collect_sound held hShadow
        have entries := enclosedEntries shape enclosure
        let observed : ArrayRel (fun x q => E1.value x = some q) native values :=
          ⟨decoded.size_eq, fun i hn hv => decode_sound (decoded.cell i hn hv)⟩
        exact ⟨values, box, observed, shape.trans enclosure.size_eq, enclosure,
          frameWidth_sound box, weightedDiscrepancy_sound nonnegative entries, maximumDiscrepancy_sound entries⟩
      · simp [computeFrameBounds, hNative, hShadow, shape, bind, Except.bind, throw] at accepted

def frameDecision (bounds : FrameBounds) : Decision :=
  let weighted := classifyUpper bounds.weightedL1 Multidimensional.budgets.weightedL1
  let component := classifyUpper bounds.componentError Multidimensional.componentLimit
  if weighted == .rejected || component == .rejected then .rejected
  else if weighted == .accepted && component == .accepted &&
      bounds.width ≤ Multidimensional.budgets.width then .accepted
  else .inconclusive

theorem frameDecision_accepted {bounds : FrameBounds}
    (h : frameDecision bounds = .accepted) :
    bounds.width ≤ Multidimensional.budgets.width ∧
    classifyUpper bounds.weightedL1 Multidimensional.budgets.weightedL1 = .accepted ∧
    classifyUpper bounds.componentError Multidimensional.componentLimit = .accepted := by
  simp only [frameDecision] at h
  split at h
  · contradiction
  · split at h
    · rename_i _ accepted
      simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc,
        and_left_comm, and_comm] using accepted
    · contradiction

end CFDLean.Exec.FV.Contracts.LongHorizon
