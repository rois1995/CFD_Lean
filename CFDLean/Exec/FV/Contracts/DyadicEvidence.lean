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

/-- All three dyadic adapters target their respective driver step, including its chosen guard. -/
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

theorem euler_real_dispatch (m : Method) (x g dt : ℚ) (u : Array (EulerState ℝ))
    (valid : EulerState ℝ → Bool) :
    sharedEulerExact m x g dt (packEuler u) =
      packEuler (eulerStep .firstOrder m.eulerIntegrator (.uniform (x : ℝ)) (g : ℝ) Real.sqrt valid (dt : ℝ) u) := by
  simp only [sharedEulerExact, unpackEuler_packEuler, sharedEulerStep_eq]
  rw [firstOrderEuler_valid_irrelevant _ _ _ _ _ (fun _ => true) valid]

theorem euler_native_dispatch (m : Method) (params : EulerParameters Float) (exactParams : EulerParameters ℚ)
    (dt : Float) (u : Array (EulerState Float)) (valid : EulerState Float → Bool) :
    (sharedEulerAdapter m params exactParams).native dt (packEuler u) =
      packEuler (FV1DDriver.observedStep (M := Id) m.eulerIntegrator (fun _ _ => ())
        ((FV1DDriver.eulerPhysics .firstOrder (.uniform params.dx) u.size params.gamma valid).fe dt)
        (FV1DDriver.eulerPhysics .firstOrder (.uniform params.dx) u.size params.gamma valid).blend u) := by
  rw [FV1DDriver.eulerPhysics_step_eq_legacy]
  simp only [sharedEulerAdapter, unpackEuler_packEuler, sharedEulerStep_eq]
  rw [firstOrderEuler_valid_irrelevant _ _ _ _ _ (fun _ => true) valid]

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
      Covers (sharedEulerAdapter m { dx, gamma, cfl, cflMax } params) (sharedEulerExact m params.dx params.gamma)
        limits initial steps reports
  | .shadow .. => False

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
    exact ⟨param, hx, hg, hc, hm, px, pg, pc, pm, start, box, rest, remaining⟩
  | shadow => contradiction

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

/-- Publish a weighted L1 bound only at a positive prefix of the same accepted
first-order Burgers run. The reported width is the decoded mesh width. -/
theorem firstOrder_weighted_prefix (m : Method) (width : Float) (precision count : Nat)
    (limits : Limits) (cfl cflMax : Float) (initial : Array Float)
    (observations : Array Step) (reports : List Summary) (prior : List Step) (last : Step) (later : List Step)
    (split : observations.toList = prior ++ last :: later)
    (accepted : checkDyadic (.burgers width m) precision count limits cfl cflMax initial observations =
      some (.ok reports)) :
    ∃ (x : ℚ) (start exactState : Array ℝ) (words : Array ℚ) (report : Summary)
      (sizes : words.size = exactState.size),
      E1.value width = some x ∧ 0 < x ∧
      ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial start ∧
      decodedTrajectory (sharedBurgersExact m x) start (prior ++ [last]) = some exactState ∧
      reports[prior.length + 1]? = some report ∧
      ArrayRel (fun w q => E1.value w = some q) last.output words ∧ report.error ≤ limits.error ∧
      (x : ℝ) * CFDLean.Time.l1Distance (fun i : Fin words.size => (words[i] : ℝ))
        (fun i => exactState[i.val]'(sizes ▸ i.isLt)) ≤ x * (words.size : ℝ) * report.error := by
  obtain ⟨x, hx, pos, start, box, rest, decoded, _, _, rfl, trace⟩ :=
    checkDyadic_sound (.burgers width m) precision count limits cfl cflMax initial observations reports accepted
  rw [split] at trace
  obtain ⟨exactState, words, enclosure, report, path, index, cells, held, sizes, _, budget, bounds⟩ :=
    report_at_prefix prior last later trace
  refine ⟨x, start, exactState, words, report, sizes, hx, pos, decoded, path, by simpa using index,
    cells, budget, weightedL1_of_componentwise _ _ _ _ (by exact_mod_cast pos.le) ?_⟩
  intro i
  have he : i.val < exactState.size := sizes ▸ i.isLt
  have hb : i.val < enclosure.size := held.size_eq.symm ▸ he
  exact (bounds i.val i.isLt hb he).2

end CFDLean.Exec.FV.Contracts.Certification
