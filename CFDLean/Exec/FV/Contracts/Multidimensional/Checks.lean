import CFDLean.Exec.E1.EulerInterval
import CFDLean.Exec.FV.Contracts.Blocks.HO.WENO
import CFDLean.Exec.FV.Contracts.HighOrderBinary64.StageBounds
import CFDLean.Exec.FV.Contracts.Multidimensional.WenoFaces

/-! Exact geometric constants and absolute stage budgets for MD64. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.E1.Interval

inductive Refusal where
  | interval (reason : Failure)
  | cfl
  | unsupportedRoute
  | geometry
  | ambiguousAdmissibility
  | densityMargin
  | pressureMargin
  | branchMismatch
  | componentBudget
  | unfinishedTrace
  | nativeProvenance
  deriving DecidableEq, Repr

variable {p : Nat}

def auditEvery {d : Nat} {ε X : Type} (check : Fin d → Except ε X) : Except ε (Array X) :=
  (Array.ofFn check).mapM id

theorem auditEvery_sound {d : Nat} {ε X : Type} {check : Fin d → Except ε X} {out : Array X}
    (success : auditEvery check = .ok out) (i : Fin d) : ∃ x, check i = .ok x := by
  have mapped := mapM_sound success
  have atInput : i.val < (Array.ofFn check).size := by simp
  have atOutput := mapped.size_eq ▸ atInput
  exact ⟨out[i.val]'atOutput, by
    simpa only [id_eq, Array.getElem_ofFn] using mapped.cell i.val atInput atOutput⟩

/-- Check each exact local Courant upper bound without the native comparison tolerance. -/
def cflChecks {d : Nat} (dt : Eval p) (rate : Mesh2D.Values (Eval p) d) : Except Refusal (Array ℚ) :=
  auditEvery fun i => do
    let box ← (dt * rate[i]).result.mapError .interval
    if box.hi > 1 / 2 then throw .cfl
    return box.hi

theorem cflChecks_sound {d : Nat} {dt : Eval p} {step : ℝ} {rate : Mesh2D.Values (Eval p) d} {exactRate : Fin d → ℝ}
    (time : dt.Fits step) (encloses : ∀ i : Fin d, Eval.Fits rate[i] (exactRate i)) {out : Array ℚ}
    (checked : cflChecks dt rate = .ok out) (i : Fin d) :
    step * exactRate i ≤ 1 / 2 := by
  obtain ⟨upper, valid⟩ := auditEvery_sound checked i
  simp only [Fin.getElem_fin] at valid
  have fit := Eval.fitsMul time (encloses i)
  cases interval : (dt * rate[i.val]).result with
  | error msg => simp [interval, Except.mapError, bind, Except.bind] at valid
  | ok box =>
    have bound : box.hi ≤ 1 / 2 := by
      by_contra cap
      have gt : box.hi > 1 / 2 := lt_of_not_ge cap
      simp only [interval, Except.mapError, bind, Except.bind, gt, ite_true] at valid
      cases valid
    have h : box.Contains (step * exactRate i) := by simpa [Eval.Fits, Fin.getElem_fin, interval, Encloses] using fit
    refine h.2.trans ?_
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le.mpr bound : (box.hi : ℝ) ≤ ((1 / 2 : ℚ) : ℝ))

def constant (p : Nat) (q : ℚ) : Eval p := ⟨round p q q⟩

theorem constant_fits (p : Nat) (q : ℚ) : (constant p q).Fits (q : ℝ) :=
  Eval.fitsConstant p q

def intervalRule (p : Nat) : CartesianWeno.Quadrature (Eval p) :=
  let a := evalSqrt (constant p (3/5)) / constant p 2
  #v[(-a, constant p (5/18)), (constant p 0, constant p (4/9)), (a, constant p (5/18))]

theorem intervalRule_related (p : Nat) : RuleRelated (intervalRule p) Blocks.gaussLegendre3 := by
  have a : (evalSqrt (constant p (3/5)) / constant p 2).Fits (Real.sqrt (3 / 5) / 2) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      Eval.fitsDiv (evalSqrt_fits (constant_fits p (3/5))) (constant_fits p 2)
  have w : (constant p (5/18)).Fits (5/18 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using constant_fits p (5/18)
  have wc : (constant p (4/9)).Fits (4/9 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using constant_fits p (4/9)
  have z : (constant p 0).Fits (0 : ℝ) := by
    simpa only [Rat.cast_zero] using constant_fits p 0
  intro i
  fin_cases i
  · exact ⟨Eval.fitsNeg a, w⟩
  · exact ⟨z, wc⟩
  · exact ⟨a, w⟩

def budgets : HighOrderBinary64.Budgets := ⟨1 / (2 ^ 24), 1 / (2 ^ 26)⟩
def componentLimit : ℚ := 1 / (2 ^ 22)

structure SlotBounds where
  width : ℚ
  weightedL1 : ℚ
  componentError : ℚ
  deriving DecidableEq, Repr

private def componentError (values : Array ℚ) (box : Array E1.Interval.Dyadic) : ℚ :=
  (0 :: values.toList.zipWith cellBound box.toList).max (List.cons_ne_nil _ _)

private theorem componentError_ge {values : Array ℚ} {box : Array E1.Interval.Dyadic} {i : Nat}
    (hv : i < values.size) (hb : i < box.size) :
    cellBound values[i] box[i] ≤ componentError values box := by
  apply List.le_max_of_mem
  apply List.mem_cons_of_mem
  have h : i < (values.toList.zipWith cellBound box.toList).length := by
    simpa only [List.length_zipWith, Array.length_toList, Nat.lt_min] using And.intro hv hb
  simpa only [List.getElem_zipWith, Array.getElem_toList] using List.getElem_mem h

def certifySlotWithLimits {p : Nat} (volume : ℚ) (limits : HighOrderBinary64.Budgets)
    (componentCap : ℚ) (words : Array Float) (state : Array (Eval p)) : Except Refusal SlotBounds := do
  let bound ← (HighOrderBinary64.boundSlot volume limits words state).mapError .interval
  let values ← (words.mapM decode).mapError .interval
  let box ← (collect state).mapError .interval
  let err := componentError values box
  if err > componentCap then throw .componentBudget
  return ⟨bound.width, bound.weightedL1, err⟩

def certifySlot {p : Nat} (volume : ℚ) (words : Array Float)
    (state : Array (Eval p)) : Except Refusal SlotBounds :=
  certifySlotWithLimits volume budgets componentLimit words state

/-- All recorded components and the total volume-weighted error lie within the audited budgets. -/
theorem certifySlot_sound {p : Nat} {volume : ℚ} {words : Array Float} {state : Array (Eval p)}
    {exactState : Array ℝ} {out : SlotBounds}
    (positive : 0 ≤ volume) (fits : EvalArray state exactState)
    (success : certifySlot volume words state = .ok out) :
    HighOrderBinary64.SoundBound volume budgets words exactState ⟨out.width, out.weightedL1⟩ ∧
    ∃ (values : Array ℚ) (size : values.size = exactState.size),
      ArrayRel (fun w q => E1.value w = some q) words values ∧
      (∀ i : Fin values.size,
        |(values[i] : ℝ) - exactState[i.val]'(size ▸ i.isLt)| ≤ (out.componentError : ℝ)) ∧
      out.componentError ≤ componentLimit := by
  cases hbound : HighOrderBinary64.boundSlot volume budgets words state with
  | error msg => simp [certifySlot, certifySlotWithLimits, hbound, Except.mapError, bind, Except.bind] at success
  | ok bound =>
    cases hvalues : words.mapM decode with
    | error msg => simp [certifySlot, certifySlotWithLimits, hbound, hvalues, Except.mapError, bind, Except.bind] at success
    | ok values =>
      cases hbox : collect state with
      | error msg => simp [certifySlot, certifySlotWithLimits, hbound, hvalues, hbox, Except.mapError, bind, Except.bind] at success
      | ok box =>
        by_cases cap : componentError values box > componentLimit
        · simp [certifySlot, certifySlotWithLimits, hbound, hvalues, hbox, cap, Except.mapError, bind, Except.bind, throw] at success
        · simp only [certifySlot, certifySlotWithLimits, hbound, hvalues, hbox, cap, Except.mapError, bind, Except.bind, ite_false,
            pure, Except.pure, Except.ok.injEq] at success
          cases success
          refine ⟨HighOrderBinary64.boundSlot_sound positive fits hbound, ?_⟩
          have decoded := mapM_sound hvalues
          have bounds := collect_sound fits hbox
          have shape : values.size = box.size := by
            by_contra diff
            simp [HighOrderBinary64.boundSlot, hvalues, hbox, diff, bind, Except.bind] at hbound
          let size := shape.trans bounds.size_eq
          refine ⟨values, size, ⟨decoded.size_eq, ?_⟩, ?_, le_of_not_gt cap⟩
          · intro i hi hj
            exact decode_sound (decoded.cell i hi hj)
          · intro i
            have hi : i.val < box.size := shape ▸ i.isLt
            exact (cell_error_le (bounds.cell i.val hi (size ▸ i.isLt))).trans
              (Rat.cast_le.mpr (componentError_ge i.isLt hi))

end CFDLean.Exec.FV.Contracts.Multidimensional
