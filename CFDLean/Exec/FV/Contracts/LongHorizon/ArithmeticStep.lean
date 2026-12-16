import CFDLean.Exec.FV.Contracts.LongHorizon.FrameBounds
import CFDLean.Exec.FV.Contracts.Multidimensional.NativeReplay
import Mathlib.Algebra.BigOperators.Fin

/-! Common per-slot report and refusal semantics of the segmented checker. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open Lean Multidimensional CFDLean.Exec.E1.Interval

inductive RefusalKind where
  | invalid
  | numerical
  | inconclusive
  | resource
  deriving DecidableEq, Repr

structure ArithmeticRefusal where
  kind : RefusalKind
  reason : String
  slot : Option Nat := none
  deriving DecidableEq, Repr

def ArithmeticRefusal.interval : Failure → ArithmeticRefusal
  | .undecidedSign | .undefinedDivision | .widthBudget | .errorBudget =>
    ⟨.inconclusive, "interval-inconclusive", none⟩
  | .endpointLimit | .resourceLimit => ⟨.resource, "arithmetic-resource-cap", none⟩
  | error => ⟨.invalid, NativeReplay.refusalCode (.interval error), none⟩

def ArithmeticRefusal.inherited : Refusal → ArithmeticRefusal
  | .interval error => ArithmeticRefusal.interval error
  | .densityMargin | .pressureMargin | .ambiguousAdmissibility | .cfl | .componentBudget =>
    ⟨.inconclusive, "interval-inconclusive", none⟩
  | .branchMismatch => ⟨.numerical, "native-branch-mismatch", none⟩
  | error => ⟨.invalid, NativeReplay.refusalCode error, none⟩

def checkedFrame {p : Nat} (volume : ℚ) (slot : Nat) (words : Array Float)
    (shadow : Array (Eval p)) : Except ArithmeticRefusal FrameBounds := do
  let bounds ← (computeFrameBounds volume words shadow).mapError fun error =>
    { ArithmeticRefusal.interval error with slot := some slot }
  match frameDecision bounds with
  | .accepted => return bounds
  | .rejected => throw ⟨.numerical, "error-budget-violated", some slot⟩
  | .inconclusive => throw ⟨.inconclusive, "interval-inconclusive", some slot⟩

def FrameSound (volume : ℚ) (native : Array Float) (real : Array ℝ) (out : FrameBounds) : Prop :=
  ∃ (values : Array ℚ) (box : Array E1.Interval.Dyadic) (shape : values.size = real.size),
    ArrayRel (fun nativeValue value => E1.value nativeValue = some value) native values ∧
    Enclosed box real ∧ (∀ i (inside : i < box.size), box[i].hi - box[i].lo ≤ out.width) ∧
    out.width ≤ budgets.width ∧ out.weightedL1.upper ≤ budgets.weightedL1 ∧ out.componentError.upper ≤ componentLimit ∧
    let errors := (values.toList.zip box.toList).zipWith
      (fun term value => |(term.1 : ℝ) - value|) real.toList
    out.weightedL1.Contains ((volume : ℝ) * errors.sum) ∧ out.componentError.Contains (errors.foldr max 0)

private theorem alignedErrors {values : Array ℚ} {box : Array E1.Interval.Dyadic} {real : Array ℝ}
    (shape : values.size = real.size) (held : Enclosed box real) :
    ((values.toList.zip box.toList).zipWith (fun term value => |(term.1 : ℝ) - value|) real.toList) =
      List.ofFn (fun i : Fin values.size => |(values[i] : ℝ) - real[i.val]'(shape ▸ i.isLt)|) := by
  apply List.ext_getElem
  · simp [shape, held.size_eq]
  · intro i hl hr
    simp only [List.getElem_zipWith, List.getElem_zip, Array.getElem_toList, List.getElem_ofFn, Fin.getElem_fin]

private theorem le_maximumError {value : ℝ} {errors : List ℝ} (present : value ∈ errors) :
    value ≤ errors.foldr max 0 := by
  induction errors with
  | nil => simp at present
  | cons first tail ih =>
    rcases List.mem_cons.mp present with (rfl | member)
    · exact le_max_left _ _
    · exact (ih member).trans (le_max_right _ _)

theorem FrameSound.toSlotSound {volume : ℚ} {native : Array Float} {real : Array ℝ} {out : FrameBounds}
    (sound : FrameSound volume native real out) : SlotSound volume native real out.legacySummary := by
  obtain ⟨values, box, shape, words, enclosure, widths, widthCap, weightedCap, componentCap, weighted, component⟩ := sound
  rw [alignedErrors shape enclosure] at weighted component
  have l1 := weighted.2
  rw [List.sum_ofFn] at l1
  refine ⟨⟨values, box, shape, words, enclosure, widths, widthCap, weightedCap, l1⟩,
    values, shape, words, ?_, componentCap⟩
  intro i
  exact (le_maximumError (List.mem_ofFn.mpr ⟨i, rfl⟩)).trans component.2

theorem checkedFrame_sound {p : Nat} {volume : ℚ} {slot : Nat} {native : Array Float}
    {shadow : Array (Eval p)} {real : Array ℝ} {out : FrameBounds}
    (nonnegative : 0 ≤ volume) (held : EvalArray shadow real)
    (accepted : checkedFrame volume slot native shadow = .ok out) :
    FrameSound volume native real out := by
  cases computed : computeFrameBounds volume native shadow with
  | error problem => simp [checkedFrame, computed, Except.mapError, bind, Except.bind] at accepted
  | ok bounds =>
    cases result : frameDecision bounds with
    | rejected | inconclusive =>
      simp [checkedFrame, computed, result, Except.mapError, bind, Except.bind, throw] at accepted
    | accepted =>
      simp [checkedFrame, computed, result, Except.mapError, bind, Except.bind, pure, Except.pure] at accepted
      subst out
      obtain ⟨words, box, decoded, shape, enclosure, widths, weighted, component⟩ :=
        computeFrameBounds_sound nonnegative held computed
      obtain ⟨withinWidth, withinWeighted, withinComponent⟩ := frameDecision_accepted result
      exact ⟨words, box, shape, decoded, enclosure, widths, withinWidth,
        classifyUpper_accepted withinWeighted, classifyUpper_accepted withinComponent, weighted, component⟩

def fromEval {p : Nat} (value : Eval p) : Except ArithmeticRefusal Bounds := do
  let box ← value.result.mapError ArithmeticRefusal.interval
  return ⟨box.lo, box.hi⟩

theorem fromEval_sound {p : Nat} {value : Eval p} {reference : ℝ} {out : Bounds}
    (held : value.Fits reference) (accepted : fromEval value = .ok out) :
    out.Contains reference := by
  cases h : value.result with
  | error problem => simp [fromEval, h, Except.mapError, bind, Except.bind] at accepted
  | ok box =>
    simp [fromEval, h, Except.mapError, bind, Except.bind, pure, Except.pure] at accepted
    subst out
    simpa [Eval.Fits, h, Encloses, Bounds.Contains, E1.Interval.Dyadic.Contains] using held

def requireLower (value : Bounds) (minimum : ℚ) (reason : String)
    (slot : Nat) : Except ArithmeticRefusal ℚ :=
  match classifyLower value minimum with
  | .accepted => .ok value.lower
  | .rejected => .error ⟨.numerical, reason, some slot⟩
  | .inconclusive => .error ⟨.inconclusive, "interval-inconclusive", some slot⟩

def requireUpper (value : Bounds) (maximum : ℚ) (reason : String)
    (slot : Nat) : Except ArithmeticRefusal ℚ :=
  match classifyUpper value maximum with
  | .accepted => .ok value.upper
  | .rejected => .error ⟨.numerical, reason, some slot⟩
  | .inconclusive => .error ⟨.inconclusive, "interval-inconclusive", some slot⟩

theorem requireLower_sound {value : Bounds} {reference : ℝ} {minimum lower : ℚ}
    {reason : String} {slot : Nat} (held : value.Contains reference)
    (accepted : requireLower value minimum reason slot = .ok lower) :
    minimum ≤ lower ∧ (lower : ℝ) ≤ reference := by
  cases h : classifyLower value minimum with
  | rejected | inconclusive => simp [requireLower, h] at accepted
  | accepted =>
    simp [requireLower, h] at accepted
    subst lower
    have cap : minimum ≤ value.lower := by
      by_contra outside
      have negated : ¬ -value.lower ≤ -minimum := by simpa using outside
      have selected : classifyUpper ⟨-value.upper, -value.lower⟩ (-minimum) = .accepted := h
      simp only [classifyUpper, negated, ite_false] at selected
      split at selected <;> contradiction
    exact ⟨cap, held.1⟩

structure ArithmeticSlot where
  bounds : FrameBounds
  densityLower : Option ℚ := none
  pressureLower : Option ℚ := none
  deriving Repr

structure ArithmeticStep (State : Type) where
  dt : ℚ
  enclosure : State
  slots : Array ArithmeticSlot
  cflUpper : ℚ
  basisWidth : Option ℚ := none
  restoredBasisWidth : Option ℚ := none

end CFDLean.Exec.FV.Contracts.LongHorizon
