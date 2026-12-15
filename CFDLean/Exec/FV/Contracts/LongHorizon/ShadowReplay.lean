import CFDLean.Exec.FV.Contracts.LongHorizon.BurgersLineReplay
import CFDLean.Exec.FV.Contracts.LongHorizon.ShadowStages

/-! Compare saved native Burgers states to one inherited scalar shadow. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open CFDLean.Exec.E1
open CFDLean.Exec.E1.Interval

structure ShadowComparison where
  steps : Array (ArithmeticStep Unit)
  radius : ℚ
  maxDefect : ℚ
  deriving Inhabited

private def shadowFailure (rejection : Shadow.Rejection) : ArithmeticRefusal :=
  match rejection.reason with
  | .norm => ⟨.invalid, "unsupported-norm", none⟩
  | .native .resourceLimit => ⟨.resource, "arithmetic-resource-cap", none⟩
  | .native .cflCap => ⟨.numerical, "shadow-cfl", none⟩
  | .native .errorBudget => ⟨.inconclusive, "interval-inconclusive", none⟩
  | .native .contractionDomain => ⟨.inconclusive, "shadow-domain", none⟩
  | .native _ => ⟨.invalid, "shadow-evidence", none⟩
  | .interval error => ArithmeticRefusal.interval error

/-- Put the inherited weighted L¹ radius around the decoded center before
running the same interval stage audit as direct replay. -/
private def shadowEntry (p : Nat) (dx radius : ℚ) (center : Array ℤ) : Array (Eval p) :=
  center.map fun point =>
    let c := Shadow.decodePoint p point
    ⟨round p (c - radius / dx) (c + radius / dx)⟩

private theorem shadowEntry_sound {p n : Nat} {dx radius : ℚ} (positive : 0 < dx)
    {points : Array ℤ} (shape : points.size = n) {state : Fin n → ℝ}
    (bounded : (dx : ℝ) * Time.l1Distance state
      (fun i => (Shadow.decodePoint p (Restart.view n points i) : ℝ)) ≤ radius) :
    EvalArray (shadowEntry p dx radius points) (Array.ofFn state) := by
  refine ⟨by simp [shadowEntry, shape], ?_⟩
  intro j hj hk
  simp only [shadowEntry, Array.size_map] at hj
  simp only [Array.size_ofFn] at hk
  let i : Fin n := ⟨j, hk⟩
  have component : |state i - (Shadow.decodePoint p (Restart.view n points i) : ℝ)| ≤
      Time.l1Distance state (fun k => (Shadow.decodePoint p (Restart.view n points k) : ℝ)) :=
    Finset.single_le_sum (f := fun k : Fin n =>
      |state k - (Shadow.decodePoint p (Restart.view n points k) : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hd : (0 : ℝ) < dx := by exact_mod_cast positive
  have proximity : |state i - (Shadow.decodePoint p (Restart.view n points i) : ℝ)| ≤
      (radius : ℝ) / dx := by
    apply (le_div_iff₀ hd).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left component hd.le).trans bounded
  have ⟨lower, upper⟩ := abs_le.mp proximity
  rw [show Restart.view n points i = points[j] by simp [Restart.view, i, getElem!_pos, hj]] at lower upper
  simp only [shadowEntry, Array.getElem_map, Array.getElem_ofFn]
  apply round_encloses
  · push_cast
    linarith only [lower]
  · push_cast
    linarith only [upper]

private abbrev ShadowRow := Multidimensional.ObservedStep × Array ℤ

private def shadowStep (row : ShadowRow) : Shadow.Step :=
  ⟨⟨row.1.timestep, row.1.slots.toArray.extract 1 6⟩, row.2⟩

private def shadowWitnesses (p : Nat) (dx : ℚ) (center : Array ℤ) :
    List Multidimensional.ObservedStep → Except ArithmeticRefusal (List ShadowRow)
  | [] => .ok []
  | obs :: tail => do
    let dt ← (decode obs.timestep).mapError ArithmeticRefusal.interval
    let next ← (Shadow.produce p .ssprk3 dx dt center).mapError ArithmeticRefusal.interval
    let rest ← shadowWitnesses p dx next tail
    return (obs, next) :: rest

private theorem shadowWitnesses_observations (p : Nat) (dx : ℚ)
    {observations : List Multidimensional.ObservedStep} {center : Array ℤ} {plan : List ShadowRow}
    (accepted : shadowWitnesses p dx center observations = .ok plan) : plan.map Prod.fst = observations := by
  induction observations generalizing center plan with
  | nil => cases accepted; rfl
  | cons obs tail ih =>
    cases hdt : decode obs.timestep with
    | error err => simp [shadowWitnesses, hdt, Except.mapError, bind, Except.bind] at accepted
    | ok dt =>
      cases hNext : Shadow.produce p .ssprk3 dx dt center with
      | error err => simp [shadowWitnesses, hdt, hNext, Except.mapError, bind, Except.bind] at accepted
      | ok next =>
        cases hRest : shadowWitnesses p dx next tail with
        | error err => simp [shadowWitnesses, hdt, hNext, hRest, Except.mapError, bind, Except.bind] at accepted
        | ok rest =>
          simp [shadowWitnesses, hdt, hNext, hRest, Except.mapError, bind, Except.bind, pure, Except.pure] at accepted
          subst plan
          simp [ih hRest]

private def qualifyShadowStages (p : Nat) (dx prior : ℚ) (points : Array ℤ) :
    List ShadowRow → List Shadow.Prefix → Except ArithmeticRefusal (List (ArithmeticStep Unit))
  | [], [] => .ok []
  | (obs, next) :: tail, report :: reports => do
    let step ← (BurgersLineReplay.mk .firstOrder dx 0).check (shadowEntry p dx prior points) obs
    let rest ← qualifyShadowStages p dx report.radius next tail reports
    return (⟨step.dt, (), step.slots, step.cflUpper, none, none⟩ : ArithmeticStep Unit) :: rest
  | _, _ => .error ⟨.invalid, "shadow-evidence", none⟩

/-- The order and all six bounds of every reported frame are attached to the
same exact trajectory, without reinitializing the exact state at a center. -/
inductive ShadowFramesSound {n : Nat} [NeZero n] (dx : ℚ) : (Fin n → ℝ) →
    List Multidimensional.ObservedStep → List (ArithmeticStep Unit) → Prop
  | nil {state} : ShadowFramesSound dx state [] []
  | cons {state : Fin n → ℝ} {obs : Multidimensional.ObservedStep}
      {rest : List Multidimensional.ObservedStep} {frame : ArithmeticStep Unit}
      {frames : List (ArithmeticStep Unit)}
      (clock : E1.value obs.timestep = some frame.dt)
      (positive : (0 : ℚ) < frame.dt)
      (slots : ∀ i : Fin 6, ∃ slot, frame.slots[i.val]? = some slot ∧
        FrameSound dx obs.slots[i]
          (exactBurgersLineSlots .firstOrder dx 0 frame.dt (Array.ofFn state))[i] slot.bounds)
      (endpoint : (exactBurgersLineSlots .firstOrder dx 0 frame.dt (Array.ofFn state))[5] =
        Array.ofFn (Restart.realStep .ssprk3 dx frame.dt state))
      (later : ShadowFramesSound dx (Restart.realStep .ssprk3 dx frame.dt state) rest frames) :
      ShadowFramesSound dx state (obs :: rest) (frame :: frames)

/-- The earlier accepted weighted-radius recurrence supplies each new entry
box. The direct checker proves all intermediate and final slot bounds. -/
private theorem qualifyShadowStages_sound {p n : Nat} [NeZero n] {dx prior : ℚ} (hdx : 0 < dx)
    {dxWord : Float} {points : Array ℤ} {native : Array Float} {state : Fin n → ℝ} {center : Fin n → ℚ}
    {plan : List ShadowRow} {reports : List Shadow.Prefix} {frames : List (ArithmeticStep Unit)}
    (radius : (dx : ℝ) * Time.l1Distance state (Restart.real center) ≤ prior)
    (centerDecoded : points.size = n ∧ center = fun i => Shadow.decodePoint p (Restart.view n points i))
    (chain : Shadow.PrefixSound .ssprk3 p dxWord dx Multidimensional.budgets.weightedL1
      state native center prior (plan.map shadowStep) reports)
    (accepted : qualifyShadowStages p dx prior points plan reports = .ok frames) :
    ShadowFramesSound dx state (plan.map Prod.fst) frames := by
  induction plan generalizing prior points native state center reports frames with
  | nil =>
    cases reports with
    | nil => cases accepted; exact .nil
    | cons next rest => simp [qualifyShadowStages] at accepted
  | cons row tail ih =>
    rcases row with ⟨obs, next⟩
    simp only [List.map_cons] at chain ⊢
    cases reports with
    | nil => cases chain
    | cons shadowReport remaining =>
      cases chain with
      | cons marked timeDecoded _ _ _ nextDecoded _ _ nextBound _ _ _ _ later =>
        have bounded : (dx : ℝ) * Time.l1Distance state
            (fun i => (Shadow.decodePoint p (Restart.view n points i) : ℝ)) ≤ prior := by
          rw [centerDecoded.2] at radius
          exact radius
        have held := shadowEntry_sound hdx centerDecoded.1 bounded
        cases hStage : (BurgersLineReplay.mk .firstOrder dx 0).check (shadowEntry p dx prior points) obs with
        | error err => simp [qualifyShadowStages, hStage, bind, Except.bind] at accepted
        | ok step =>
          cases hRest : qualifyShadowStages p dx shadowReport.radius next tail remaining with
          | error err => simp [qualifyShadowStages, hStage, hRest, bind, Except.bind] at accepted
          | ok rest =>
            simp [qualifyShadowStages, hStage, hRest, bind, Except.bind, pure, Except.pure] at accepted
            subst frames
            obtain ⟨clock, positive, _, slots⟩ := BurgersLineReplay.check_sound _ held hStage
            change E1.value obs.timestep = some marked at timeDecoded
            have same : marked = step.dt := Option.some.inj (timeDecoded.symm.trans clock)
            subst marked
            have endpoint : (exactBurgersLineSlots .firstOrder dx 0 step.dt (Array.ofFn state))[5] =
                Array.ofFn (Restart.realStep .ssprk3 dx step.dt state) := by
              change sharedBurgersExact .ssprk3 dx step.dt (Array.ofFn state) = _
              exact Restart.sharedExact_eq .ssprk3 dx step.dt state
            exact .cons clock positive slots endpoint (ih nextBound nextDecoded later hRest)

/-- Use the established shadow checker to inherit each radius, and qualify
all six states from the original trajectory's corresponding entry box. -/
def checkBurgersShadow (p : Nat) (dxWord : Float) (initial : Array Float)
    (observations : Array Multidimensional.ObservedStep) : Except ArithmeticRefusal ShadowComparison := do
  let dx ← (decode dxWord).mapError ArithmeticRefusal.interval
  unless 0 < dx do throw ⟨.invalid, "geometry", none⟩
  let decoded ← (initial.mapM decode).mapError ArithmeticRefusal.interval
  let genesis := decoded.map (Shadow.floorPoint p)
  let plan ← shadowWitnesses p dx genesis observations.toList
  let saved := (plan.map shadowStep).toArray
  let checked ← (Shadow.check .ssprk3 p .weightedL1 dxWord Multidimensional.budgets.weightedL1
    SSPRK3.coefficientWords initial genesis saved).mapError shadowFailure
  let frames ← qualifyShadowStages p dx checked.initialReport.radius genesis plan checked.reports
  let final := checked.reports.getLastD checked.initialReport
  let maxDefect := checked.reports.foldl (fun soFar step => max soFar step.defect) 0
  return ⟨frames.toArray, final.radius, maxDefect⟩

/-- Every native shadow report bounds the original exact trajectory, from
word-decoded genesis through the ordered stage slots of every record. -/
theorem burgersLineShadowSegments_sound (p : Nat) (dxWord : Float) (initial : Array Float)
    (observations : Array Multidimensional.ObservedStep) {out : ShadowComparison}
    (accepted : checkBurgersShadow p dxWord initial observations = .ok out) :
    ∃ (dx : ℚ) (n : Nat) (nonzero : NeZero n) (first : Restart.Frame n initial),
      E1.value dxWord = some dx ∧ initial.mapM E1.value = some first.rats ∧
      @ShadowFramesSound n nonzero dx (Restart.real first.vec) observations.toList out.steps.toList := by
  cases hWidth : decode dxWord with
  | error problem => simp [checkBurgersShadow, hWidth, Except.mapError, bind, Except.bind] at accepted
  | ok dx =>
    by_cases positive : 0 < dx
    · cases hInitial : initial.mapM decode with
      | error problem =>
        simp [checkBurgersShadow, hWidth, positive, hInitial, Except.mapError, bind, Except.bind] at accepted
      | ok values =>
        let genesis := values.map (Shadow.floorPoint p)
        cases hPlan : shadowWitnesses p dx genesis observations.toList with
        | error problem =>
          simp [checkBurgersShadow, hWidth, positive, hInitial, genesis, hPlan, Except.mapError,
            bind, Except.bind] at accepted
        | ok plan =>
          let saved := (plan.map shadowStep).toArray
          cases hChecked : Shadow.check .ssprk3 p .weightedL1 dxWord Multidimensional.budgets.weightedL1
              SSPRK3.coefficientWords initial genesis saved with
          | error problem =>
            simp [checkBurgersShadow, hWidth, positive, hInitial, genesis, hPlan, saved, hChecked,
              Except.mapError, bind, Except.bind] at accepted
          | ok checked =>
            cases hFrames : qualifyShadowStages p dx checked.initialReport.radius genesis plan checked.reports with
            | error problem =>
              simp [checkBurgersShadow, hWidth, positive, hInitial, genesis, hPlan, saved, hChecked,
                hFrames, Except.mapError, bind, Except.bind] at accepted
            | ok frames =>
              simp [checkBurgersShadow, hWidth, positive, hInitial, genesis, hPlan, saved, hChecked,
                hFrames, Except.mapError, bind, Except.bind, pure, Except.pure] at accepted
              subst out
              have hDecoded := decode_sound hWidth
              have width : checked.dx = dx := Option.some.inj (checked.widthDecoded.symm.trans hDecoded)
              let _ : NeZero checked.n := checked.nonzero
              obtain ⟨_, initialWords, initialRadius, _, _, allSteps⟩ := Shadow.check_sound hChecked
              change (checked.dx : ℝ) * Time.l1Distance (Restart.real checked.first.vec)
                (Restart.real checked.center) ≤ checked.initialReport.radius at initialRadius
              rw [width] at initialRadius allSteps
              refine ⟨dx, checked.n, checked.nonzero, checked.first, hDecoded, initialWords, ?_⟩
              rw [← shadowWitnesses_observations p dx hPlan]
              simpa using qualifyShadowStages_sound positive initialRadius checked.centersDecoded (by
                simpa [saved] using allSteps) hFrames
    · simp [checkBurgersShadow, hWidth, positive, Except.mapError, bind, Except.bind, throw] at accepted

end CFDLean.Exec.FV.Contracts.LongHorizon
