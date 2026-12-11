import CFDLeanFP.BurgersFE.Manifest

namespace CFDLeanFP.BurgersFE

open CFDLean CFDLean.Exec CFDLean.Exec.FV.Contracts.APriori
open E1 E1.SSPRK3

private abbrev Saved := FV1DDriver.SavedStep Float

private theorem checked_ssprk3_at {req : Request} {n : Nat} {width : Float} {initial old : Array Float}
    {params : PreparedSSPRK3 req n width initial} {k : Nat} {saved : List Saved}
    (checked : ValidatedSSPRK3Trace params k old saved) (j : Nat) (hj : j < saved.length) :
    Nonempty (SavedSSPRK3Witness params (k+j) (stateAt old saved j) saved[j]) := by
  induction checked generalizing j with
  | nil => simp at hj
  | @cons k old step tail witness rest ih =>
    cases j with
    | zero => exact ⟨by simpa [stateAt] using witness⟩
    | succ j =>
      have q := ih j (by simpa using hj)
      simpa [stateAt, Nat.succ_eq_add_one, Nat.add_right_comm, Nat.add_assoc] using q

/-- An issued SSPRK3 row is tied to the exact saved words and bounds the error at every prefix. -/
theorem ssprk3_manifest_sound (req : Request) (n : Nat) (planned : Option Nat) (width : Float)
    (initial : Array Float) (count : Nat) (saved : List (FV1DDriver.SavedStep Float))
    (params : PreparedSSPRK3 req n width initial) (qualification : String) {row : Lean.Json}
    (prepared : prepareSSPRK3 req n planned width initial = .ok params)
    (issued : issuePreparedSSPRK3 params count saved qualification = .ok row)
    (captured : CapturedSSPRK3 width saved) :
    ∃ rows : List Lean.Json,
      prepareSSPRK3 req n planned width initial = .ok params ∧
      (let rat (q : ℚ) := Lean.toJson (toString q)
       let inputs := params.inputs
       let bounds := params.bounds
       let budgets := bounds.stageBudgets
       row = Lean.Json.mkObj [
         ("status", "accepted"), ("norm", "weighted-l1"), ("integrator", "ssprk3"),
         ("B₀", rat inputs.B₀), ("B", rat inputs.B), ("d", rat inputs.d), ("T", rat inputs.T),
         ("budget", rat req.budget), ("N", Lean.toJson n), ("K", Lean.toJson req.maxSteps),
         ("stage_allowances", Lean.Json.mkObj [("e1", rat budgets.e1), ("e2", rat budgets.e2),
           ("r2", rat budgets.r2), ("e3", rat budgets.e3), ("r3", rat budgets.r3)]),
         ("operation_peaks", Lean.Json.mkObj [("euler", rat bounds.euler.peak),
           ("middle_blend", rat bounds.middle.peak), ("final_blend", rat bounds.final.peak)]),
         ("stage_growth", rat bounds.growth), ("local_allowance", rat (bounds.localAllowance inputs.B)),
         ("native_qualification", Lean.toJson qualification), ("prefixes", Lean.toJson rows)]) ∧
      saved.length = count ∧ 0 < count ∧ count ≤ req.maxSteps ∧ rows.length = count + 1 ∧
      ∀ k ≤ count, (∀ j < k, E1.value (wordAt saved j) = some (timeAt saved j) ∧
          0 ≤ timeAt saved j ∧ timeAt saved j ≤ params.inputs.T) ∧
        rows[k]? = some (Lean.Json.mkObj [("prefix", Lean.toJson k),
          ("weighted_l1_upper_bound", Lean.toJson (toString (params.boundAt k)))]) ∧
        params.boundAt k ≤ req.budget ∧
        ∃ qs : Fin n → ℚ, DecodedCells (stateAt initial saved k) qs ∧
          (∀ i, |qs i| ≤ params.inputs.B₀ + (k : ℚ) * params.bounds.growth) ∧
          letI : NeZero n := ⟨Nat.ne_of_gt params.inputs.positiveCells⟩
          let exactState := exactTrajectory (params.inputs.d : ℝ)
            (fun j => (timeAt saved j : ℝ)) (Restart.real params.inputs.frame.vec) k
          exactState ∈ Box n (params.inputs.B₀ : ℝ) ∧
          (params.inputs.d : ℝ) * Time.l1Distance (Restart.real qs) exactState ≤ (params.boundAt k : ℝ) := by
  let inputs := params.inputs
  let _ : NeZero n := ⟨Nat.ne_of_gt inputs.positiveCells⟩
  unfold issuePreparedSSPRK3 checkSSPRK3 at issued
  cases hrun : validateSSPRK3Run params count saved with
  | error bad => simp [hrun, bind, Except.bind] at issued
  | ok run =>
    let rows := (List.range (count + 1)).map (prefixSSPRK3Json params)
    have hrow : row = acceptedSSPRK3Json params qualification rows := by
      simpa [hrun, bind, Except.bind, pure, Except.pure, rows] using issued.symm
    have slot (j : Nat) (hj : j < count) : j < saved.length := by simpa [run.exactCount] using hj
    have witness (j : Nat) (hj : j < count) := (checked_ssprk3_at run.trace j (slot j hj)).some
    have schedule (j : Nat) (hj : j < count) :
        E1.value (wordAt saved j) = some (timeAt saved j) ∧
          0 ≤ timeAt saved j ∧ timeAt saved j ≤ inputs.T := by
      let w := (witness j hj).words
      have dtEq : wordAt saved j = (saved[j]'(slot j hj)).dt := by
        simp [wordAt, List.getElem?_eq_getElem (slot j hj)]
      have ht : timeAt saved j = w.t := by simp [timeAt, dtEq, w.timeDecoded]
      exact ⟨by simpa only [dtEq, ht] using w.timeDecoded, ht.symm ▸ w.timeRange⟩
    have observed (j : Nat) (hj : j < count) :
        stateAt initial saved (j+1) =
          (observe width (wordAt saved j) (stateAt initial saved j)
            (stageBudgets inputs.B inputs.d inputs.T)).output := by
      rw [stateAt_succ _ _ _ (slot j hj), ← (witness j hj).words.input]
      have h := captured j (slot j hj)
      have outputBudget (old : Array Float) (dt : Float) (b : Budgets) :
          (observe width dt old default).output = (observe width dt old b).output := rfl
      rw [← outputBudget]
      simpa only [wordAt, List.getElem?_eq_getElem (slot j hj), Option.map_some, Option.getD_some] using h
    have first : DecodedCells (stateAt initial saved 0) inputs.frame.vec := by
      rw [show stateAt initial saved 0 = initial by simp [stateAt]]
      refine ⟨inputs.frame.sameSize, fun i => ?_⟩
      have hi : i.val < initial.size := inputs.frame.sameSize ▸ i.isLt
      simpa [Restart.view, getElem!_pos, hi] using decoded_initial inputs.frame i
    have amplitude : 0 ≤ inputs.B :=
      (abs_nonneg (inputs.frame.vec ⟨0, inputs.positiveCells⟩)).trans
        ((inputs.initialBound _).trans inputs.envelope)
    have hFE : (forwardEuler inputs.B inputs.d inputs.T).peak ≤ maxFinite := by
      change (ssprk3Bounds inputs.B inputs.d inputs.T).euler.peak ≤ _
      rw [← params.boundsComputed]
      exact params.eulerFinite
    have hMiddle : (blendBound inputs.B (3/4) (1/4)).peak ≤ maxFinite := by
      change (ssprk3Bounds inputs.B inputs.d inputs.T).middle.peak ≤ _
      rw [← params.boundsComputed]
      exact params.middleFinite
    have hFinal : (blendBound inputs.B thirdQ twoThirdsQ).peak ≤ maxFinite := by
      change (ssprk3Bounds inputs.B inputs.d inputs.T).final.peak ≤ _
      rw [← params.boundsComputed]
      exact params.finalFinite
    have hGrowth : params.bounds.growth = stageGrowth inputs.B inputs.d inputs.T := by
      rw [params.boundsComputed]
      rfl
    have hRetention : inputs.B₀ + (req.maxSteps : ℚ) * stageGrowth inputs.B inputs.d inputs.T ≤ inputs.B := by
      rw [← hGrowth]
      exact params.retentionGuard
    refine ⟨rows, prepared, hrow, run.exactCount, run.positive, run.withinSteps, by simp [rows], ?_⟩
    intro k within
    have budget : params.boundAt k ≤ req.budget := by
      cases k with
      | zero => simpa [PreparedSSPRK3.boundAt] using inputs.budgetNonnegative
      | succ j => simpa [Nat.succ_eq_add_one, Nat.add_comm] using (witness j (by omega)).withinBudget
    obtain ⟨qs, decoded, retained, box, error⟩ :=
      ssprk3_trajectory_prefix count req.maxSteps run.withinSteps (stateAt initial saved)
        (wordAt saved) (timeAt saved) inputs.frame.vec first inputs.initialBound
        inputs.widthDecoded inputs.widthPositive amplitude inputs.capNonnegative schedule observed hFE hMiddle hFinal
        params.cflGuard hRetention fp3_coefficient_words k within
    have emitted : rows[k]? = some (prefixSSPRK3Json params k) := by
      simp [rows, show k < count + 1 by omega]
    refine ⟨fun j hj => schedule j (by omega), emitted, budget, qs, decoded, ?_, box, ?_⟩
    · simpa only [hGrowth] using retained
    · rw [PreparedSSPRK3.boundAt, params.boundsComputed]
      push_cast
      exact error

end CFDLeanFP.BurgersFE
