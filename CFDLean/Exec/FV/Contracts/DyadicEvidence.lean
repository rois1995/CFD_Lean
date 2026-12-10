import CFDLean.Exec.FV.Contracts.CertificateSelection

/-! Exact discrete references and per-prefix quantitative information from the dyadic checkers. -/

namespace CFDLean.Exec.FV.Contracts.Certification

open E1.Interval FV1D

theorem firstOrder_reference {n : Nat} [NeZero n] (m : Method) (dx dt : ℚ)
    (u : Fin n → ℝ) :
    sharedBurgersExact m dx dt (Array.ofFn u) = Array.ofFn (E1.Restart.realStep m dx dt u) := by
  rw [sharedBurgersExact, Method.sharedStep_eq]
  cases m
  · exact (represents_iff_eq_ofFn _ _).mp (eulerStepArray_refines _ _ (represents_ofFn _))
  · exact (represents_iff_eq_ofFn _ _).mp (ssprk3StepArray_refines _ _ (represents_ofFn _))

/-- The shadow and interval references follow the same decoded timestep schedule at every prefix. -/
theorem firstOrder_prefix_reference {n : Nat} [NeZero n] (m : Method) (dx : ℚ)
    (u : Fin n → ℝ) (times : List ℚ) :
    times.foldl (fun a dt => sharedBurgersExact m dx dt a) (Array.ofFn u) =
      Array.ofFn (times.foldl (fun v dt => E1.Restart.realStep m dx dt v) u) := by
  induction times generalizing u with
  | nil => rfl
  | cons t ts ih => simpa only [List.foldl_cons, firstOrder_reference] using ih (E1.Restart.realStep m dx t u)

theorem firstOrder_prefix_size {n : Nat} [NeZero n] (m : Method) (dx : ℚ)
    (u : Fin n → ℝ) (times : List ℚ) :
    (times.foldl (fun a dt => sharedBurgersExact m dx dt a) (Array.ofFn u)).size = n := by
  rw [firstOrder_prefix_reference, Array.size_ofFn]

theorem weightedL1_of_componentwise {n : Nat} (dx e : ℝ) (a b : Fin n → ℝ)
    (positive : 0 ≤ dx) (bound : ∀ i, |a i - b i| ≤ e) :
    dx * CFDLean.Time.l1Distance a b ≤ dx * n * e := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ positive
  calc
    CFDLean.Time.l1Distance a b ≤ ∑ _ : Fin n, e := Finset.sum_le_sum (fun i _ => bound i)
    _ = _ := by simp

/-- The first-order Burgers adapter uses the uniform driver step at the selected precision. -/
theorem firstOrder_step_dispatch {α : Type} [Scalar α] [ScalarSign α] [∀ n, OfNat α n]
    (m : Method) (dx dt : α) (u : Array α) :
    m.sharedStep dx dt u = burgersStep .firstOrder m.eulerIntegrator (.uniform dx) dt u := by
  rw [Method.sharedStep_eq]
  cases m <;> rfl

theorem muscl_native_dispatch (l : Limiter) (t : TimeIntegrator) (dx : Float) (x : ℚ)
    (dt : Float) (u : Array Float) :
    (directMusclAdapter l t dx x).native dt u = FV1DDriver.observedStep (M := Id) t (fun _ _ => ())
      ((FV1DDriver.burgersPhysics (.muscl l) (.uniform dx) u.size).fe dt)
      (FV1DDriver.burgersPhysics (.muscl l) (.uniform dx) u.size).blend u := by
  rw [FV1DDriver.burgersPhysics_step_eq_legacy]
  exact sharedMusclStep_eq l t dx dt u

theorem firstOrder_native_dispatch (m : Method) (p : Nat) (dx : Float) (x : ℚ) (dt : Float) (u : Array Float) :
    (sharedBurgersAdapter m p dx x).native dt u =
      FV1DDriver.observedStep (M := Id) m.eulerIntegrator (fun _ _ => ())
        ((FV1DDriver.burgersPhysics .firstOrder (.uniform dx) u.size).fe dt)
        (FV1DDriver.burgersPhysics .firstOrder (.uniform dx) u.size).blend u := by
  rw [FV1DDriver.burgersPhysics_step_eq_legacy]
  exact firstOrder_step_dispatch m dx dt u

theorem muscl_real_dispatch (l : Limiter) (t : TimeIntegrator) (x dt : ℚ) (u : Array ℝ) :
    sharedMusclExact l t x dt u = burgersStep (.muscl l) t (.uniform (x : ℝ)) (dt : ℝ) u :=
  sharedMusclStep_eq l t (x : ℝ) (dt : ℝ) u

theorem firstOrder_real_dispatch (m : Method) (x dt : ℚ) (u : Array ℝ) :
    sharedBurgersExact m x dt u = burgersStep .firstOrder m.eulerIntegrator (.uniform (x : ℝ)) (dt : ℝ) u :=
  firstOrder_step_dispatch m (x : ℝ) (dt : ℝ) u

/-- Flat words are in density, momentum, energy order for each successive cell. -/
theorem euler_packed_component {α : Type} (cells : Array (EulerState α))
    (i : Fin cells.size) (k : Fin 3) :
    (packEuler cells)[i.val * 3 + k.val]'(by simp only [size_packEuler]; omega) = cells[i] k := by
  simp only [packEuler, Array.getElem_ofFn]
  have hd : (i.val * 3 + k.val) / 3 = i.val := by omega
  have hm : (i.val * 3 + k.val) % 3 = k.val := by omega
  simp only [hm]
  have hi : (⟨(i.val * 3 + k.val) / 3, by omega⟩ : Fin cells.size) = i := Fin.ext hd
  exact congrArg (fun j : Fin cells.size => cells[j] k) hi

theorem euler_real_dispatch (m : Method) (x g dt : ℚ) (words : Array ℝ)
    (valid : EulerState ℝ → Bool) :
    sharedEulerExact m x g dt words =
      packEuler (eulerStep .firstOrder m.eulerIntegrator (.uniform (x : ℝ)) (g : ℝ) Real.sqrt valid
        (dt : ℝ) (unpackEuler words)) := by
  simp only [sharedEulerExact, sharedEulerStep_eq]
  rw [firstOrderEuler_valid_irrelevant _ _ _ _ _ (fun _ => true) valid]

theorem euler_native_dispatch (m : Method) (params : EulerParameters Float) (exactParams : EulerParameters ℚ)
    (dt : Float) (words : Array Float) (valid : EulerState Float → Bool) :
    (sharedEulerAdapter m params exactParams).native dt words =
      packEuler (FV1DDriver.observedStep (M := Id) m.eulerIntegrator (fun _ _ => ())
        ((FV1DDriver.eulerPhysics .firstOrder (.uniform params.dx) (unpackEuler words).size params.gamma valid).fe dt)
        (FV1DDriver.eulerPhysics .firstOrder (.uniform params.dx) (unpackEuler words).size params.gamma valid).blend
        (unpackEuler words)) := by
  rw [FV1DDriver.eulerPhysics_firstOrder_observed]
  change packEuler (sharedEulerStep m params.dx params.gamma Float.sqrt dt (unpackEuler words)) =
    packEuler (FV1D.Compatibility.runLegacySchedule m.eulerIntegrator
      (sharedEulerFE params.dx params.gamma Float.sqrt valid dt) eulerBlend (unpackEuler words))
  rw [show sharedEulerFE params.dx params.gamma Float.sqrt valid dt =
      sharedEulerFE params.dx params.gamma Float.sqrt (fun _ => true) dt from funext (sharedEulerFE_valid _ _ _ _ _)]
  rfl

/-- Execute the chosen interval checker on the recorded words. The fixed-grid shadow
family has its own checker and yields no dyadic verdict. -/
def checkDyadic {p : Path} (w : Witness p) (precision count : Nat) (limits : Limits)
    (cfl cflMax : Float) (initial : Array Float) (steps : Array Step) :
    Option (Except Rejection (List Summary)) :=
  match w with
  | .burgers dx m => some (checkSharedBurgers m precision count limits dx initial steps)
  | .muscl dx l t => some (checkDirectMuscl l t count limits dx initial steps)
  | .euler gamma dx m =>
    some (checkSharedEuler m count limits { dx, gamma, cfl, cflMax } initial steps)
  | .shadow .. => none

/-- Prefix zero decodes the initial words exactly. Every following report concerns
the next observed output and the exact trajectory evolved from that starting point. -/
def Covers (a : Adapter) (step : ℚ → Array ℝ → Array ℝ) (limits : Limits)
    (initial : Array Float) (observations : Array Step) (reports : List Summary) : Prop :=
  ∃ (start : Array ℝ) (box : Array E1.Interval.Dyadic) (rest : List Summary),
    ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial start ∧
    Enclosed box start ∧ (∀ i (hi : i < box.size), box[i].lo = box[i].hi) ∧
    reports = ⟨0, 0⟩ :: rest ∧ TraceSound a step limits initial start box observations.toList rest

/-- The selected reference, native adapter and decoded parameters of a successful run. -/
def DyadicCoverage {p : Path} (w : Witness p) (precision : Nat) (limits : Limits)
    (cfl cflMax : Float) (initial : Array Float) (steps : Array Step) (reports : List Summary) : Prop :=
  match w with
  | .burgers dx m => ∃ x, E1.value dx = some x ∧ 0 < x ∧
      Covers (sharedBurgersAdapter m precision dx x) (sharedBurgersExact m x) limits initial steps reports
  | .muscl dx l t => ∃ x, E1.value dx = some x ∧ 0 < x ∧
      Covers (directMusclAdapter l t dx x) (sharedMusclExact l t x) limits initial steps reports
  | .euler gamma dx m =>
    ∃ params : EulerParameters ℚ,
      E1.value dx = some params.dx ∧ E1.value gamma = some params.gamma ∧
      E1.value cfl = some params.cfl ∧ E1.value cflMax = some params.cflMax ∧
      eulerMargin ≤ params.dx ∧ 1 < params.gamma ∧ 0 < params.cfl ∧ params.cfl ≤ params.cflMax ∧
      initial.size % 3 = 0 ∧
      (∀ s ∈ steps.toList, s.output.size % 3 = 0) ∧
      Covers (sharedEulerAdapter m { dx, gamma, cfl, cflMax } params) (sharedEulerExact m params.dx params.gamma)
        limits initial steps reports
  | .shadow .. => False

private theorem euler_initial_shape {m : Method} {count : Nat} {limits : Limits} {params : EulerParameters Float}
    {initial : Array Float} {steps : Array Step} {reports : List Summary}
    (h : checkSharedEuler m count limits params initial steps = .ok reports) : initial.size % 3 = 0 := by
  by_contra invalid
  change ((if initial.size % 3 ≠ 0 then Except.error (⟨.shape, 0⟩ : Rejection) else _) >>= _) = _ at h
  simp [invalid, bind, Except.bind] at h

private theorem euler_output_shape {m : Method} {params : EulerParameters Float} {q : EulerParameters ℚ}
    {limits : Limits} {old : Array Float} {initial : Array ℝ} {box : Array E1.Interval.Dyadic}
    {ss : List Step} {reports : List Summary}
    (h : TraceSound (sharedEulerAdapter m params q) (sharedEulerExact m q.dx q.gamma)
      limits old initial box ss reports) :
    ∀ s ∈ ss, s.output.size % 3 = 0 := by
  induction h with
  | nil => simp
  | cons _ _ _ _ native _ _ _ _ _ _ _ _ _ ih =>
    intro s mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [native, sharedEulerAdapter]
    · exact ih s mem

theorem checkDyadic_sound {p : Path} (w : Witness p) (precision count : Nat) (limits : Limits)
    (cfl cflMax : Float) (initial : Array Float) (steps : Array Step) (reports : List Summary)
    (accepted : checkDyadic w precision count limits cfl cflMax initial steps = some (.ok reports)) :
    DyadicCoverage w precision limits cfl cflMax initial steps reports := by
  cases w with
  | burgers dx m => exact checkSharedBurgers_sound (Option.some.inj accepted)
  | muscl dx l t => exact checkDirectMuscl_sound (Option.some.inj accepted)
  | euler g dx m =>
    obtain ⟨param, start, box, rest, hx, hg, hc, hm, px, pg, pc, pm, remaining⟩ :=
      checkSharedEuler_sound (params := { dx, gamma := g, cfl, cflMax }) (Option.some.inj accepted)
    exact ⟨param, hx, hg, hc, hm, px, pg, pc, pm, euler_initial_shape (Option.some.inj accepted),
      euler_output_shape remaining.2.2.2.2, start, box, rest, remaining⟩
  | shadow => contradiction

/-- The decoder and every actual step preserve whole conserved triples on an accepted trace. -/
theorem euler_run_packing (m : Method) (width gamma : Float) (precision count : Nat) (limits : Limits)
    (cfl cflMax : Float) (initial : Array Float) (steps : Array Step) (reports : List Summary)
    (accepted : checkDyadic (.euler gamma width m) precision count limits cfl cflMax initial steps =
      some (.ok reports)) :
    packEuler (unpackEuler initial) = initial ∧
    (∀ s ∈ steps.toList, packEuler (unpackEuler s.output) = s.output) ∧
    ∃ start : Array ℝ, ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial start ∧
      packEuler (unpackEuler start) = start := by
  obtain ⟨_, _, _, _, _, _, _, _, _, shape, every, start, _, _, decoded, _⟩ :=
    checkDyadic_sound (.euler gamma width m) precision count limits cfl cflMax initial steps reports accepted
  exact ⟨packEuler_unpackEuler initial shape, fun s hs => packEuler_unpackEuler _ (every s hs),
    start, decoded, packEuler_unpackEuler _ (decoded.size_eq ▸ shape)⟩

/-- Follow the reference using exactly the recorded and decoded timestep words. -/
noncomputable def decodedTrajectory (step : ℚ → Array ℝ → Array ℝ) (initial : Array ℝ) :
    List Step → Option (Array ℝ)
  | [] => some initial
  | s :: tail => (E1.value s.dt).bind fun dt => decodedTrajectory step (step dt initial) tail

/-- The timestep decoder used for the interval report also supplies the shadow
reference with the same schedule, including failure on an undecodable word. -/
theorem decoded_shadow_reference {n : Nat} [NeZero n] (m : Method) (dx : ℚ)
    (u : Fin n → ℝ) (observations : List Step) :
    decodedTrajectory (sharedBurgersExact m dx) (Array.ofFn u) observations =
      (observations.mapM (fun s => E1.value s.dt)).map
        (fun times => Array.ofFn (times.foldl (fun v dt => E1.Restart.realStep m dx dt v) u)) := by
  induction observations generalizing u with
  | nil => rfl
  | cons s tail ih =>
    cases h : E1.value s.dt with
    | none => simp [decodedTrajectory, List.mapM_cons, h]
    | some dt =>
      simp only [decodedTrajectory, List.mapM_cons, h, Option.bind_some, firstOrder_reference, ih]
      cases tail.mapM (fun t => E1.value t.dt) <;> rfl

/-- Read any positive-prefix report of the accepted interval trace.
This retains both the outward width and the error on each actual observed component. -/
theorem report_at_prefix {a : Adapter} {step : ℚ → Array ℝ → Array ℝ} {limits : Limits}
    {old : Array Float} {initial : Array ℝ} {box : Array E1.Interval.Dyadic} {reports : List Summary}
    (prior : List Step) (last : Step) (later : List Step)
    (trace : TraceSound a step limits old initial box (prior ++ last :: later) reports) :
    ∃ (exactState : Array ℝ) (words : Array ℚ) (enclosure : Array E1.Interval.Dyadic) (report : Summary),
      decodedTrajectory step initial (prior ++ [last]) = some exactState ∧
      reports[prior.length]? = some report ∧
      ArrayRel (fun w q => E1.value w = some q) last.output words ∧ Enclosed enclosure exactState ∧
      words.size = exactState.size ∧ report.width ≤ limits.width ∧ report.error ≤ limits.error ∧
      ∀ i (hw : i < words.size) (hb : i < enclosure.size) (he : i < exactState.size),
        enclosure[i].hi - enclosure[i].lo ≤ report.width ∧
        |(words[i] : ℝ) - exactState[i]| ≤ (report.error : ℝ) := by
  induction prior generalizing old initial box reports with
  | nil =>
    cases trace with
    | cons dt words ht _ _ decoded _ held shape _ width error bounds _ =>
      refine ⟨_, words, _, _, ?_, rfl, decoded, held, shape.symm.trans held.size_eq, width, error, ?_⟩
      · simp [decodedTrajectory, ht]
      · intro i hw hb he
        obtain ⟨bw, be, distance⟩ := bounds i hw hb he
        exact ⟨bw, distance.trans (by exact_mod_cast be)⟩
  | cons s rest ih =>
    cases trace with
    | cons dt _ ht _ _ _ _ _ _ _ _ _ _ tail =>
      obtain ⟨exactState, words, enclosure, report, path, atIndex, restProof⟩ := ih tail
      exact ⟨exactState, words, enclosure, report, by simpa [decodedTrajectory, ht] using path,
        by simpa using atIndex, restProof⟩

/-- Use the full checker report list, whose first entry describes the initial words. -/
theorem Covers.report_at_prefix {a : Adapter} {step : ℚ → Array ℝ → Array ℝ} {limits : Limits}
    {old : Array Float} {obs : Array Step} {reports : List Summary}
    (covered : Covers a step limits old obs reports) (prior : List Step) (last : Step) (later : List Step)
    (split : obs.toList = prior ++ last :: later) :
    ∃ (start exactState : Array ℝ) (words : Array ℚ) (enclosure : Array E1.Interval.Dyadic) (r : Summary),
      ArrayRel (fun w v => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = v) old start ∧
      decodedTrajectory step start (prior ++ [last]) = some exactState ∧
      reports[prior.length + 1]? = some r ∧
      ArrayRel (fun w q => E1.value w = some q) last.output words ∧ Enclosed enclosure exactState ∧
      words.size = exactState.size ∧ r.width ≤ limits.width ∧ r.error ≤ limits.error ∧
      ∀ i (hw : i < words.size) (hb : i < enclosure.size) (he : i < exactState.size),
        enclosure[i].hi - enclosure[i].lo ≤ r.width ∧ |(words[i] : ℝ) - exactState[i]| ≤ (r.error : ℝ) := by
  obtain ⟨start, _, _, decoded, _, _, rfl, trace⟩ := covered
  rw [split] at trace
  obtain ⟨exactState, words, enclosure, r, path, index, proof⟩ :=
    Certification.report_at_prefix prior last later trace
  exact ⟨start, exactState, words, enclosure, r, decoded, path, by simpa using index, proof⟩

/-- At prefix zero exact decoding incurs zero weighted error on any interval family. -/
theorem Covers.initial_weighted {a : Adapter} {step : ℚ → Array ℝ → Array ℝ} {limits : Limits}
    {old : Array Float} {obs : Array Step} {reports : List Summary}
    (covered : Covers a step limits old obs reports) (dx : ℝ) :
    ∃ (start : Array ℝ) (word : Fin old.size → ℚ) (size : old.size = start.size),
      (∀ i, E1.value old[i] = some (word i)) ∧ reports[0]? = some ⟨0, 0⟩ ∧
      dx * CFDLean.Time.l1Distance (fun i => (word i : ℝ)) (fun i => start[i.val]'(size ▸ i.isLt)) = 0 := by
  obtain ⟨start, _, _, decoded, _, _, rfl, _⟩ := covered
  have cells (i : Fin old.size) := decoded.cell i.val i.isLt (decoded.size_eq ▸ i.isLt)
  choose q hq hreal using cells
  exact ⟨start, q, decoded.size_eq, hq, rfl, by simp [CFDLean.Time.l1Distance, hreal]⟩

private theorem continuation_ok {ε α β : Type} {a : Except ε α} {f : α → Except ε β} {v : β}
    (h : (a >>= f) = .ok v) : ∃ x, f x = .ok v := by
  cases a with
  | error => contradiction
  | ok x => exact ⟨x, h⟩

private theorem firstOrder_nonempty {m : Method} {p count : Nat} {limits : Limits} {dx : Float}
    {initial : Array Float} {obs : Array Step} {reports : List Summary}
    (h : checkSharedBurgers m p count limits dx initial obs = .ok reports) : 0 < initial.size := by
  obtain ⟨_, checked⟩ := continuation_ok
    (f := fun x => check (directBurgersAdapter m p dx x) p count limits initial obs) h
  by_contra empty
  change ((if obs.size = count then Except.ok () else Except.error _) >>= fun _ =>
    (if 16 ≤ p ∧ p ≤ 256 ∧ 0 < initial.size ∧ _ then Except.ok () else Except.error _) >>= _) = _ at checked
  by_cases length : obs.size = count <;> simp [length, empty, bind, Except.bind] at checked

/-- Publish a weighted L1 bound only at a positive prefix of the same accepted
first-order Burgers run. The reported width is the decoded mesh width. -/
theorem firstOrder_weighted_prefix (m : Method) (width : Float) (precision count : Nat)
    (limits : Limits) (cfl cflMax : Float) (initial : Array Float)
    (observations : Array Step) (reports : List Summary) (prior : List Step) (last : Step) (later : List Step)
    (split : observations.toList = prior ++ last :: later)
    (accepted : checkDyadic (.burgers width m) precision count limits cfl cflMax initial observations =
      some (.ok reports)) :
    ∃ (x : ℚ) (start exactState : Array ℝ) (words : Array ℚ) (report : Summary)
      (sizes : words.size = exactState.size) (nonempty : NeZero start.size),
      E1.value width = some x ∧ 0 < x ∧
      ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial start ∧
      decodedTrajectory (sharedBurgersExact m x) start (prior ++ [last]) = some exactState ∧
      (letI := nonempty
       ((prior ++ [last]).mapM (fun s => E1.value s.dt)).map
         (fun ts => Array.ofFn (ts.foldl (fun u dt => E1.Restart.realStep m x dt u)
           (fun i : Fin start.size => start[i.val]))) = some exactState) ∧
      reports[prior.length + 1]? = some report ∧
      ArrayRel (fun w q => E1.value w = some q) last.output words ∧ report.error ≤ limits.error ∧
      (x : ℝ) * CFDLean.Time.l1Distance (fun i : Fin words.size => (words[i] : ℝ))
        (fun i => exactState[i.val]'(sizes ▸ i.isLt)) ≤ x * (words.size : ℝ) * report.error := by
  obtain ⟨x, hx, pos, covered⟩ :=
    checkDyadic_sound (.burgers width m) precision count limits cfl cflMax initial observations reports accepted
  obtain ⟨start, exactState, words, enclosure, report, decoded, path, index, cells, held, sizes, _, budget, bounds⟩ :=
    covered.report_at_prefix prior last later split
  have : NeZero start.size := ⟨Nat.ne_of_gt (decoded.size_eq ▸ firstOrder_nonempty (Option.some.inj accepted))⟩
  have indexed := decoded_shadow_reference m x (fun i : Fin start.size => start[i.val]) (prior ++ [last])
  rw [Array.ofFn_getElem, path] at indexed
  refine ⟨x, start, exactState, words, report, sizes, inferInstance, hx, pos, decoded, path, indexed.symm, index,
    cells, budget, weightedL1_of_componentwise _ _ _ _ (by exact_mod_cast pos.le) ?_⟩
  intro i
  have he : i.val < exactState.size := sizes ▸ i.isLt
  have hb : i.val < enclosure.size := held.size_eq.symm ▸ he
  exact (bounds i.val i.isLt hb he).2

end CFDLean.Exec.FV.Contracts.Certification
