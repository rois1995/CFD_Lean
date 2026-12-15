import CFDLean.Exec.FV.Contracts.HighOrderBinary64.IntervalStages

namespace CFDLean.Exec.FV.Contracts.HighOrderBinary64

open E1.Interval

structure Budgets where
  width : ℚ
  weightedL1 : ℚ
  deriving DecidableEq, Repr

structure StageBound where
  width : ℚ
  weightedL1 : ℚ
  deriving DecidableEq, Repr

private def largest (values : List ℚ) : ℚ :=
  (0 :: values).max (List.cons_ne_nil _ _)

private theorem le_largest {values : List ℚ} {q : ℚ} (member : q ∈ values) :
    q ≤ largest values :=
  List.le_max_of_mem (List.mem_cons_of_mem 0 member)

/-- Use the maximum component error and the decoded uniform cell volume. -/
def stageBound (width : ℚ) (words : Array ℚ) (box : Array E1.Interval.Dyadic) : StageBound :=
  ⟨largest (box.toList.map (fun d => d.hi - d.lo)),
    width * words.size * largest (words.toList.zipWith cellBound box.toList)⟩

theorem stageBound_sound {width : ℚ} {words : Array ℚ} {box : Array E1.Interval.Dyadic} {real : Array ℝ}
    (positive : 0 ≤ width) (hs : words.size = box.size) (held : Enclosed box real) :
    (∀ i (hi : i < box.size), box[i].hi - box[i].lo ≤ (stageBound width words box).width) ∧
    (width : ℝ) * Time.l1Distance (fun i : Fin words.size => (words[i] : ℝ))
      (fun i => real[i.val]'((hs.trans held.size_eq) ▸ i.isLt)) ≤
      ((stageBound width words box).weightedL1 : ℝ) := by
  constructor
  · intro i hi
    apply le_largest
    exact List.mem_map.mpr ⟨box[i], List.getElem_mem (l := box.toList) (by simpa using hi), rfl⟩
  · simp only [stageBound, Rat.cast_mul, Rat.cast_natCast]
    apply Certification.weightedL1_of_componentwise _ _ _ _ (by exact_mod_cast positive)
    intro i
    have hb : i.val < box.size := hs ▸ i.isLt
    apply (cell_error_le (held.cell i.val hb ((hs.trans held.size_eq) ▸ i.isLt))).trans
    apply Rat.cast_le.mpr
    apply le_largest
    have hi : i.val < (words.toList.zipWith cellBound box.toList).length := by
      simpa only [List.length_zipWith, Array.length_toList, Nat.lt_min] using And.intro i.isLt hb
    simpa only [List.getElem_zipWith, Array.getElem_toList, Fin.getElem_fin] using List.getElem_mem hi

private def checkBudget (limits : Budgets) (bound : StageBound) : Except Failure Unit :=
  if bound.width > limits.width then .error .widthBudget
  else if bound.weightedL1 > limits.weightedL1 then .error .errorBudget
  else .ok ()

/-- Decode only finite observations, enforce the complete cell frame, and test exact budgets. -/
def boundSlot {p : Nat} (width : ℚ) (limits : Budgets) (words : Array Float)
    (state : IntervalState p) : Except Failure StageBound := do
  let values ← words.mapM decode
  let box ← collect state
  if values.size ≠ box.size then Except.error .shape
  let bound := stageBound width values box
  checkBudget limits bound
  return bound

def SoundBound (width : ℚ) (limits : Budgets) (words : Array Float) (real : Array ℝ)
    (bound : StageBound) : Prop :=
    ∃ (values : Array ℚ) (box : Array E1.Interval.Dyadic) (size : values.size = real.size),
      ArrayRel (fun w q => E1.value w = some q) words values ∧ Enclosed box real ∧
      (∀ i (hi : i < box.size), box[i].hi - box[i].lo ≤ bound.width) ∧ bound.width ≤ limits.width ∧
      bound.weightedL1 ≤ limits.weightedL1 ∧
      (width : ℝ) * Time.l1Distance (fun i : Fin values.size => (values[i] : ℝ))
        (fun i => real[i.val]'(size ▸ i.isLt)) ≤ (bound.weightedL1 : ℝ)

theorem boundSlot_sound {p : Nat} {width : ℚ} {limits : Budgets} {words : Array Float}
    {state : IntervalState p} {real : Array ℝ} {bound : StageBound}
    (positive : 0 ≤ width) (hState : EvalArray state real)
    (success : boundSlot width limits words state = .ok bound) :
    SoundBound width limits words real bound := by
  cases hWords : words.mapM decode with
  | error e => simp [boundSlot, hWords, bind, Except.bind] at success
  | ok values =>
    cases hBox : collect state with
    | error e => simp [boundSlot, hWords, hBox, bind, Except.bind] at success
    | ok box =>
      by_cases hSize : values.size = box.size
      · have checked : (checkBudget limits (stageBound width values box)).map
            (fun _ => stageBound width values box) = .ok bound := by
          simpa [boundSlot, hWords, hBox, hSize, bind, Except.bind, pure, Except.pure,
            Except.map] using success
        have decoded := mapM_sound hWords
        have contained := collect_sound hState hBox
        have hCells : ArrayRel (fun w q => E1.value w = some q) words values :=
          ⟨decoded.size_eq, fun i hw hv => decode_sound (decoded.cell i hw hv)⟩
        simp only [checkBudget] at checked
        split at checked
        · contradiction
        split at checked
        · contradiction
        rename_i hw he
        change Except.ok (stageBound width values box) = .ok bound at checked
        cases checked
        have hBound := stageBound_sound positive hSize contained
        exact ⟨values, box, hSize.trans contained.size_eq, hCells, contained, hBound.1,
          le_of_not_gt hw, le_of_not_gt he, hBound.2⟩
      · simp [boundSlot, hWords, hBox, hSize, bind, Except.bind] at success

end CFDLean.Exec.FV.Contracts.HighOrderBinary64
