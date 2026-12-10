import CFDLean.Exec.FV.Contracts.DyadicEvidence

namespace CFDLean.Exec.FV.Contracts.Certification

open E1 E1.Interval

/-- Only the last stage is observed by the FV driver's save callback. -/
def reconstructedRecord (m : Method) (width : Float) (s : FV1DDriver.SavedStep Float) : Restart.Record :=
  ⟨s.dt, Restart.sharedNativeStages m width s.dt s.input⟩

theorem reconstructed_output (m : Method) (width : Float) (s : FV1DDriver.SavedStep Float) :
    (reconstructedRecord m width s).output =
      FV1DDriver.observedStep (M := Id) m.eulerIntegrator (fun _ _ => ())
        ((FV1DDriver.burgersPhysics .firstOrder (.uniform width) s.input.size).fe s.dt)
        (FV1DDriver.burgersPhysics .firstOrder (.uniform width) s.input.size).blend s.input := by
  rw [← firstOrder_native_dispatch m 80 width 0 s.dt s.input]
  change (Restart.Record.mk s.dt (Restart.sharedNativeStages m width s.dt s.input)).output =
    m.sharedStep width s.dt s.input
  cases m
  · rfl
  · simp only [Restart.Record.output, Restart.sharedNativeStages, Restart.nativeStages, FV.ssprk3Slots_eq]
    rfl

inductive ShadowCenters where
  | internal
  | external (initial : Array ℤ) (frames : Array (Array ℤ))

/-- The same bound is available before allocating callback storage. -/
def shadowCapacity (precision cells count : Nat) : Bool :=
  16 ≤ precision && precision ≤ 256 && 0 < cells && cells ≤ 4096 &&
    0 < count && count ≤ 4096 && cells * count ≤ 262144

/-- An accepted checker input satisfies the limits used before saving the native trace. -/
theorem shadowAccepted_preflight {m : Method} {width : Float} {p : Nat} {budget : ℚ}
    {initial : Array Float} {points : Array ℤ} {steps : Array Shadow.Step}
    {checked : Shadow.Checked m p width budget initial points steps.toList}
    (accepted : Shadow.check m p .weightedL1 width budget SSPRK3.kernelCoefficientWords initial points steps =
      .ok checked) :
    shadowCapacity p initial.size steps.size = true ∧
      ∃ dx, E1.value width = some dx ∧ 0 < dx ∧ 0 ≤ budget ∧
        budget.num.natAbs < 2^2048 ∧ budget.den < 2^2048 := by
  unfold Shadow.check at accepted
  simp only [ne_eq, not_true_eq_false, ↓reduceIte] at accepted
  split at accepted
  · contradiction
  · rename_i capacity
    split at accepted
    · rename_i nonempty
      split at accepted
      · contradiction
      · rename_i dx hdx
        split at accepted
        · rename_i positive
          split at accepted
          · contradiction
          · rename_i parameters
            simp only [not_or, not_lt, not_le] at capacity parameters
            have stepsPos : 0 < steps.size := by
              by_contra h
              exact capacity.2.2.2.1 (Array.isEmpty_iff_size_eq_zero.mpr (by omega))
            exact ⟨by simp [shadowCapacity, capacity.1, capacity.2.1, Nat.pos_of_ne_zero nonempty,
              capacity.2.2.1, stepsPos,
              capacity.2.2.2.2.1, capacity.2.2.2.2.2], dx, hdx, positive, parameters⟩
        · contradiction
    · contradiction

/-- Each row retains the saved step number, actual timestep, and bit-exact input and output.
The intermediate SSPRK3 arrays come from the production reconstruction. -/
inductive ShadowMatches (m : Method) (width : Float) :
    Nat → Array Float → List (FV1DDriver.SavedStep Float) → List Shadow.Step → Prop where
  | nil (k old) : ShadowMatches m width k old [] []
  | cons {k old saved tail row rows}
      (number : saved.number = k) (input : saved.input = old)
      (stages : row.native = reconstructedRecord m width saved)
      (output : row.native.output = saved.output)
      (rest : ShadowMatches m width (k+1) saved.output tail rows) :
      ShadowMatches m width k old (saved :: tail) (row :: rows)

private def shadowRows (m : Method) (width : Float) (dx : ℚ) (p : Nat) (centers : ShadowCenters)
    (k : Nat) (old : Array Float) (points : Array ℤ) :
    (saved : List (FV1DDriver.SavedStep Float)) →
    Except Shadow.Rejection {rows : List Shadow.Step // ShadowMatches m width k old saved rows}
  | [] => .ok ⟨[], .nil ..⟩
  | s :: tail => do
    let record := reconstructedRecord m width s
    if number : s.number = k then
      if words : s.input.map Float.toBits = old.map Float.toBits ∧
          record.output.map Float.toBits = s.output.map Float.toBits then
        let next ← match centers with
          | .internal => do
            let some dt := E1.value s.dt | throw ⟨.native .nonfinite, k⟩
            (Shadow.produce p m dx dt points).mapError fun e => ⟨.interval e, k⟩
          | .external _ frames =>
            match frames[k-1]? with
            | none => throw ⟨.native .shape, k⟩
            | some frame => pure frame
        let rest ← shadowRows m width dx p centers (k+1) s.output next tail
        have injective := Array.map_inj_right (fun _ _ h => E1.toBits_injective h)
        return ⟨⟨record, next⟩ :: rest.val,
          .cons (row := ⟨record, next⟩) number (injective.mp words.1) rfl
            ((Array.map_inj_right (fun _ _ h => E1.toBits_injective h)).mp words.2) rest.property⟩
      else throw ⟨.native .wordBinding, k⟩
    else throw ⟨.native .shape, k⟩

structure CheckedShadowRun (m : Method) (width : Float) (p : Nat) (norm : Shadow.NormClaim)
    (budget : ℚ) (initial : Array Float) (saved : Array (FV1DDriver.SavedStep Float)) where
  initialPoints : Array ℤ
  steps : Array Shadow.Step
  matchesSaved : ShadowMatches m width 1 initial saved.toList steps.toList
  checked : Shadow.Checked m p width budget initial initialPoints steps.toList
  accepted : Shadow.check m p norm width budget SSPRK3.kernelCoefficientWords initial initialPoints steps = .ok checked

/-- On a preparation failure, let the checker diagnose any earlier prefix. This
replay issues no reports. For a failure at step one, the checker still needs a
nonempty input to reach its initial checks. An empty center frame rejects at
step one, and only its prefix-zero diagnosis is eligible here. -/
private def earliestShadowFailure (m : Method) (width : Float) (dx : ℚ) (p : Nat)
    (norm : Shadow.NormClaim) (budget : ℚ) (centers : ShadowCenters) (initial : Array Float)
    (points : Array ℤ) (saved : Array (FV1DDriver.SavedStep Float)) (failure : Shadow.Rejection) :
    Shadow.Rejection := Id.run do
  let rows := if failure.step ≤ 1 then
      match saved[0]? with
      | none => #[]
      | some first => #[Shadow.Step.mk (reconstructedRecord m width first) #[]]
    else
      match shadowRows m width dx p centers 1 initial points (saved.extract 0 (failure.step-1)).toList with
      | .error _ => #[]
      | .ok prior => prior.val.toArray
  if rows.isEmpty then return failure
  match Shadow.check m p norm width budget SSPRK3.kernelCoefficientWords initial points rows with
  | .error prior => return if prior.step < failure.step then prior else failure
  | .ok _ => return failure

/-- A successful result retains the complete replay input and the actual checker's verdict. -/
def checkSavedShadow (m : Method) (width : Float) (p : Nat) (norm : Shadow.NormClaim)
    (budget : ℚ) (centers : ShadowCenters) (initial : Array Float) (saved : Array (FV1DDriver.SavedStep Float)) :
    Except Shadow.Rejection (CheckedShadowRun m width p norm budget initial saved) := do
  if norm ≠ .weightedL1 then throw ⟨.norm, 0⟩
  if !shadowCapacity p initial.size saved.size then throw ⟨.native .resourceLimit, 0⟩
  let some dx := E1.value width | throw ⟨.native .nonfinite, 0⟩
  if dx ≤ 0 ∨ budget < 0 ∨ budget.num.natAbs ≥ 2^2048 ∨ budget.den ≥ 2^2048 then
    throw ⟨.native .invalidParameters, 0⟩
  let points ← match centers with
    | .internal => do
      let some words := initial.mapM E1.value | throw ⟨.native .nonfinite, 0⟩
      pure (words.map (Shadow.floorPoint p))
    | .external first _ => pure first
  let rows ← (shadowRows m width dx p centers 1 initial points saved.toList).mapError
    (earliestShadowFailure m width dx p norm budget centers initial points saved)
  match h : Shadow.check m p norm width budget SSPRK3.kernelCoefficientWords initial points rows.val.toArray with
  | .error e => throw e
  | .ok checked =>
    if let .external _ frames := centers then
      if saved.size < frames.size then throw ⟨.native .shape, saved.size + 1⟩
    return ⟨points, rows.val.toArray, by simpa using rows.property, checked, h⟩

private theorem saved_prefix_bound {n : Nat} [NeZero n] {m : Method} {p k : Nat}
    {width : Float} {dx budget r : ℚ} {q : Fin n → ℝ} {center : Fin n → ℚ} {before : Array Float}
    (prior : List (FV1DDriver.SavedStep Float)) (last : FV1DDriver.SavedStep Float)
    (later : List (FV1DDriver.SavedStep Float)) {steps : List Shadow.Step} {reports : List Shadow.Prefix}
    (bound : ShadowMatches m width k before (prior ++ last :: later) steps)
    (sound : Shadow.PrefixSound m p width dx budget q before center r steps reports) :
    ∃ (times : List ℚ) (words : Array ℚ) (report : Shadow.Prefix),
      (prior ++ [last]).mapM (fun s => E1.value s.dt) = some times ∧
      last.number = k + prior.length ∧ last.output.mapM E1.value = some words ∧ last.output.size = n ∧
      reports[prior.length]? = some report ∧ report.total = report.radius + report.nativeDistance ∧
      report.total ≤ budget ∧ (dx : ℝ) * CFDLean.Time.l1Distance
        (times.foldl (fun u dt => Restart.realStep m dx dt u) q)
        (Restart.real (Restart.view n words)) ≤ (report.total : ℝ) := by
  induction prior generalizing k before q center r steps reports with
  | nil =>
    cases bound with
    | cons number _ stages output _ =>
      cases sound with
      | cons dt ht _ frame _ _ _ _ _ _ total native budgetOK _ =>
        have decoded : E1.value last.dt = some dt := by simpa [stages, reconstructedRecord] using ht
        exact ⟨[dt], frame.rats, _, by simp [List.mapM_cons, decoded], by simpa using number,
          output ▸ frame.decoded, output ▸ frame.sameSize, rfl, total, budgetOK, native⟩
  | cons s rest ih =>
    cases bound with
    | cons _ _ stages output tail =>
      cases sound with
      | cons dt ht _ _ _ _ _ _ _ _ _ _ _ tailSound =>
        have decoded : E1.value s.dt = some dt := by simpa [stages, reconstructedRecord] using ht
        rw [output] at tailSound
        obtain ⟨times, words, rep, schedule, idx, frame, size, atIndex, fields, limit, dist⟩ := ih tail tailSound
        exact ⟨dt :: times, words, rep, by simp [List.mapM_cons, decoded, schedule],
          by simp only [List.length_cons]; omega, frame, size, by simpa using atIndex, fields, limit, dist⟩

/-- The issued trace binds the reported defects, radii, native distances and totals
to the accepted weighted-L1 checker on these exact cells, centers and stage words. -/
theorem CheckedShadowRun.trace_sound {m width p norm budget initial saved}
    (run : CheckedShadowRun m width p norm budget initial saved) :
    norm = .weightedL1 ∧ ShadowMatches m width 1 initial saved.toList run.steps.toList ∧
      @Shadow.PrefixSound run.checked.n run.checked.nonzero m p width run.checked.dx budget
        (Restart.real run.checked.first.vec) initial run.checked.center run.checked.initialReport.radius
        run.steps.toList run.checked.reports := by
  cases norm with
  | weightedL1 => exact ⟨rfl, run.matchesSaved, (Shadow.check_sound run.accepted).2.2.2.2.2⟩
  | unsupported =>
    have h := run.accepted
    change Except.error (Shadow.Rejection.mk .norm 0) = Except.ok run.checked at h
    contradiction

/-- Prefix zero refers to the decoded initial frame and to the first report of this checker run. -/
theorem CheckedShadowRun.initial_weighted {m width p norm budget initial saved}
    (run : CheckedShadowRun m width p norm budget initial saved) :
    initial.mapM E1.value = some run.checked.first.rats ∧ initial.size = run.checked.n ∧
      E1.value width = some run.checked.dx ∧
      (run.checked.dx : ℝ) * CFDLean.Time.l1Distance
        (Restart.real run.checked.first.vec) (Restart.real run.checked.center) ≤
        run.checked.initialReport.radius ∧
      run.checked.initialReport.total = run.checked.initialReport.radius + run.checked.initialReport.nativeDistance ∧
      (run.checked.dx : ℝ) * CFDLean.Time.l1Distance
        (Restart.real run.checked.first.vec) (Restart.real (Restart.view run.checked.n run.checked.first.rats)) ≤
        run.checked.initialReport.total ∧
      run.checked.initialReport.total ≤ budget := by
  obtain ⟨dx, decoded, centerBound, initialBound, limit, _⟩ := Shadow.check_sound run.accepted
  exact ⟨decoded, run.checked.first.sameSize, dx, centerBound, run.checked.initialTotal, initialBound, limit⟩

/-- The positive-prefix error uses the callback's output words and the exact trajectory
at the decoded saved timesteps. The index is the callback's step number. -/
theorem CheckedShadowRun.weighted_prefix {m width p norm budget initial saved}
    (run : CheckedShadowRun m width p norm budget initial saved)
    (prior : List (FV1DDriver.SavedStep Float)) (last : FV1DDriver.SavedStep Float)
    (later : List (FV1DDriver.SavedStep Float)) (split : saved.toList = prior ++ last :: later) :
    ∃ (times : List ℚ) (words : Array ℚ) (report : Shadow.Prefix),
      (prior ++ [last]).mapM (fun s => E1.value s.dt) = some times ∧
      last.number = prior.length + 1 ∧ last.output.mapM E1.value = some words ∧
      initial.size = run.checked.n ∧ last.output.size = run.checked.n ∧
      (run.checked.initialReport :: run.checked.reports)[last.number]? = some report ∧
      report.total = report.radius + report.nativeDistance ∧ report.total ≤ budget ∧
      (run.checked.dx : ℝ) * CFDLean.Time.l1Distance
        (times.foldl (fun u dt => @Restart.realStep run.checked.n run.checked.nonzero m run.checked.dx dt u)
          (Restart.real (Restart.view run.checked.n run.checked.first.rats)))
        (Restart.real (Restart.view run.checked.n words)) ≤ (report.total : ℝ) := by
  let _ := run.checked.nonzero
  have observed := run.matchesSaved
  rw [split] at observed
  obtain ⟨_, _, _, _, _, checked⟩ := Shadow.check_sound run.accepted
  obtain ⟨times, words, report, schedule, number, frame, size, atIndex, fields, limit, dist⟩ :=
    saved_prefix_bound prior last later observed checked
  have idx : last.number = prior.length + 1 := by omega
  exact ⟨times, words, report, schedule, idx, frame, run.checked.first.sameSize, size,
    by simpa [idx] using atIndex, fields, limit, dist⟩

end CFDLean.Exec.FV.Contracts.Certification
