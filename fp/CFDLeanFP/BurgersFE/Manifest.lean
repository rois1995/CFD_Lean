import CFDLeanFP.BurgersFE.Trajectory
import CFDLean.Exec.FV.Contracts.APrioriRun

namespace CFDLeanFP.BurgersFE

open CFDLean CFDLean.Exec CFDLean.Exec.FV.Contracts.APriori
open E1 E1.Interval

private abbrev Saved := FV1DDriver.SavedStep Float


private theorem stateAt_succ (initial : Array Float) (saved : List Saved) (j : Nat)
    (hj : j < saved.length) : stateAt initial saved (j+1) = saved[j].output := by
  induction saved generalizing initial j with
  | nil => simp at hj
  | cons step tail ih =>
    cases j with
    | zero => simp [stateAt]
    | succ j => exact ih step.output j (by simpa using hj)

private theorem checked_at {req : Request} {n : Nat} {width : Float} {initial old : Array Float}
    {params : Prepared req n width initial} {k : Nat} {saved : List Saved}
    (checked : ValidatedTrace params k old saved) (j : Nat) (hj : j < saved.length) :
    Nonempty (SavedWitness params (k+j) (stateAt old saved j) saved[j]) := by
  induction checked generalizing j with
  | nil => simp at hj
  | @cons k old step tail witness rest ih =>
    cases j with
    | zero => exact ⟨by simpa [stateAt] using witness⟩
    | succ j =>
      have q := ih j (by simpa using hj)
      simpa [stateAt, Nat.succ_eq_add_one, Nat.add_right_comm, Nat.add_assoc] using q

private theorem array_ofFn_view {α : Type} [Inhabited α] {n : Nat} (a : Array α)
    (size : a.size = n) : Array.ofFn (Restart.view n a) = a := by
  apply Array.ext (by simp [size])
  intro i hi hj
  simp [Restart.view, getElem!_pos, hj]


private theorem mapM_length {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (accepted : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    change some [] = some ys at accepted
    cases accepted
    rfl
  | cons x tail ih =>
    cases head : f x <;> cases rest : tail.mapM f <;>
      simp [List.mapM_cons, head, rest, bind, Option.bind] at accepted
    subst ys
    simp [ih _ rest]

private theorem decoded_initial {n : Nat} {initial : Array Float} (frame : Restart.Frame n initial)
    (i : Fin n) : E1.value (Restart.view n initial i) = some (frame.vec i) := by
  have listDecoded : initial.toList.mapM E1.value = some frame.rats.toList := by
    rw [← Array.toList_mapM, frame.decoded]
    rfl
  have size : frame.rats.size = n := by
    have same := mapM_length E1.value initial.toList frame.rats.toList listDecoded
    simpa [frame.sameSize] using same
  have oldIndex : i.val < initial.size := by simp [frame.sameSize]
  have newIndex : i.val < frame.rats.size := by simp [size]
  have cell := decoded_entry frame.decoded i.val
  simpa [Restart.view, Restart.Frame.vec, getElem!_pos, oldIndex, newIndex,
    Array.getElem?_eq_getElem oldIndex, Array.getElem?_eq_getElem newIndex] using cell


/-- Each emitted prefix carries the checked error against the discrete evolution of the saved timetable. -/
private theorem validated_prefix_sound {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : Prepared req n width initial) {count : Nat} {saved : List (FV1DDriver.SavedStep Float)}
    {rows : List Lean.Json} (checked : CFDLean.Exec.FV.Contracts.APriori.check params count saved = .ok rows)
    (captured : CapturedFE width saved) (k : Nat) (within : k ≤ count) :
    saved.length = count ∧ 0 < count ∧ count ≤ req.maxSteps ∧ rows.length = count + 1 ∧
    (stateAt initial saved k).size = n ∧
    (∀ j < k, E1.value (wordAt saved j) = some (timeAt saved j) ∧
      0 ≤ timeAt saved j ∧ timeAt saved j ≤ params.T) ∧
    rows[k]? = some (prefixJson params k) ∧ (boundAt params k) ≤ req.budget ∧
    ∃ qs : Fin n → ℚ,
      (∀ i, E1.value (Restart.view n (stateAt initial saved k) i) = some (qs i)) ∧
      letI : NeZero n := ⟨Nat.ne_of_gt params.positiveCells⟩
      let exactState := ((List.range k).map (timeAt saved)).foldl
        (fun state t => Restart.realStep .forwardEuler params.d t state) (Restart.real params.frame.vec)
      exactState ∈ Set.Icc (fun _ => -(params.B₀ : ℝ)) (fun _ => (params.B₀ : ℝ)) ∧
        (params.d : ℝ) * Time.l1Distance (Restart.real qs) exactState ≤ (boundAt params k : ℝ) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt params.positiveCells⟩
  unfold CFDLean.Exec.FV.Contracts.APriori.check at checked
  cases hrun : validateRun params count saved with
  | error bad => simp [hrun, bind, Except.bind] at checked
  | ok run =>
    have hrows : (List.range (count + 1)).map (prefixJson params) = rows := by
      simpa [hrun, bind, Except.bind, pure, Except.pure] using checked
    have slot (j : Nat) (hj : j < count) : j < saved.length := by simpa [run.exactCount] using hj
    have witness (j : Nat) (hj : j < count) :=
      (checked_at run.trace j (slot j hj)).some
    have sizeAt (j : Nat) (hj : j ≤ count) : (stateAt initial saved j).size = n := by
      cases j with
      | zero => simpa [stateAt] using params.frame.sameSize
      | succ j =>
        rw [stateAt_succ _ _ _ (slot j (by omega))]
        exact (witness j (by omega)).frame.sameSize
    have schedule (j : Nat) (hj : j < count) :
        E1.value (wordAt saved j) = some (timeAt saved j) ∧
          0 ≤ timeAt saved j ∧ timeAt saved j ≤ params.T := by
      let w := witness j hj
      have dtEq : wordAt saved j = (saved[j]'(slot j hj)).dt := by
        simp [wordAt, List.getElem?_eq_getElem (slot j hj)]
      have ht : timeAt saved j = w.t := by simp [timeAt, dtEq, w.timeDecoded]
      exact ⟨by simpa only [dtEq, ht] using w.timeDecoded, ht.symm ▸ w.timeRange⟩
    have steps (j : Nat) (hj : j < count) :
        let old := Array.ofFn (Restart.view n (stateAt initial saved j))
        let p := FV1DDriver.burgersPhysics .firstOrder (.uniform width) old.size
        Array.ofFn (Restart.view n (stateAt initial saved (j+1))) =
          (FV1DDriver.observedStep (M := Id) .forwardEuler (fun _ _ => ()) (p.fe (wordAt saved j)) p.blend old :
            Array Float) := by
      dsimp only
      rw [array_ofFn_view _ (sizeAt j hj.le), array_ofFn_view _ (sizeAt (j+1) hj)]
      have w := witness j hj
      rw [stateAt_succ _ _ _ (slot j hj), ← w.input]
      simpa [wordAt, List.getElem?_eq_getElem (slot j hj)] using captured j (slot j hj)
    have budget : boundAt params k ≤ req.budget := by
      cases k with
      | zero => simpa [boundAt] using params.budgetNonnegative
      | succ j => simpa [boundAt, Nat.succ_eq_add_one, Nat.add_comm] using (witness j (by omega)).withinBudget
    obtain ⟨qs, decoded, _, retained, dist⟩ :=
      trajectory_prefix count req.maxSteps run.withinSteps
        (fun j => Restart.view n (stateAt initial saved j)) (wordAt saved) (timeAt saved)
        params.frame.vec params.widthDecoded params.widthPositive (by simpa [stateAt] using decoded_initial params.frame)
        params.initialBound params.envelope params.capNonnegative schedule steps
        (params.boundComputed ▸ params.finiteGuard) params.cflGuard
        (params.boundComputed ▸ params.retentionGuard) k within
    have row : rows[k]? = some (prefixJson params k) := by
      rw [← hrows]
      simp [show k < count + 1 by omega]
    have cardinality : rows.length = count + 1 := by rw [← hrows]; simp
    refine ⟨run.exactCount, run.positive, run.withinSteps, cardinality, sizeAt k within,
      fun j hj => schedule j (by omega), row, budget, qs, decoded, retained, ?_⟩
    rw [boundAt, params.boundComputed]
    push_cast
    exact dist

/-- The issued row syntax and weighted bound are derived from the exact preflight and trace validators. -/
theorem manifest_sound (req : Request) (n : Nat) (planned : Option Nat) (width : Float)
    (initial : Array Float) (count : Nat) (saved : List (FV1DDriver.SavedStep Float))
    (params : Prepared req n width initial) (qualification : String) {row : Lean.Json}
    (prepared : prepare req n planned width initial = .ok params)
    (checked : issuePrepared params count saved qualification = .ok row)
    (captured : CapturedFE width saved) :
    ∃ rows : List Lean.Json,
      prepare req n planned width initial = .ok params ∧
      (let rat (q : ℚ) := Lean.toJson (toString q)
       row = Lean.Json.mkObj [
         ("status", Lean.toJson "accepted"), ("norm", Lean.toJson "weighted-l1"),
         ("B₀", rat params.B₀), ("B", rat params.B), ("d", rat params.d), ("T", rat params.T),
         ("D", rat params.bound.error), ("peak", rat params.bound.peak), ("budget", rat req.budget),
         ("N", Lean.toJson n), ("K", Lean.toJson req.maxSteps),
         ("native_qualification", Lean.toJson qualification), ("prefixes", Lean.toJson rows)]) ∧
      saved.length = count ∧ 0 < count ∧ count ≤ req.maxSteps ∧ rows.length = count + 1 ∧
      ∀ k ≤ count, (stateAt initial saved k).size = n ∧
        (∀ j < k, E1.value (wordAt saved j) = some (timeAt saved j) ∧
          0 ≤ timeAt saved j ∧ timeAt saved j ≤ params.T) ∧
        rows[k]? = some (prefixJson params k) ∧ boundAt params k ≤ req.budget ∧
        ∃ qs : Fin n → ℚ,
          (∀ i, E1.value (Restart.view n (stateAt initial saved k) i) = some (qs i)) ∧
          letI : NeZero n := ⟨Nat.ne_of_gt params.positiveCells⟩
          let exactState := ((List.range k).map (timeAt saved)).foldl
            (fun state t => Restart.realStep .forwardEuler params.d t state) (Restart.real params.frame.vec)
          exactState ∈ Set.Icc (fun _ => -(params.B₀ : ℝ)) (fun _ => (params.B₀ : ℝ)) ∧
            (params.d : ℝ) * Time.l1Distance (Restart.real qs) exactState ≤ (boundAt params k : ℝ) := by
  unfold issuePrepared at checked
  cases hcheck : CFDLean.Exec.FV.Contracts.APriori.check params count saved with
  | error bad => simp [hcheck, bind, Except.bind] at checked
  | ok rows =>
    have rowEq : acceptedJson params qualification rows = row := by
      simpa [hcheck, bind, Except.bind, pure, Except.pure] using checked
    have each k within := validated_prefix_sound params hcheck captured k within
    obtain ⟨length, positive, limit, cardinality, _⟩ := each 0 (Nat.zero_le _)
    refine ⟨rows, prepared, rowEq.symm, length, positive, limit, cardinality, ?_⟩
    intro k within
    exact (each k within).2.2.2.2

end CFDLeanFP.BurgersFE
