import CFDLean.Exec.E1.ShadowScalar
import CFDLean.Exec.E1.RestartSoundness

namespace CFDLean.Exec.E1.Shadow

open CFDLean.Exec
open CFDLean.Exec.E1.Interval (Method)
open CFDLean.Exec.FV (ShuOsherTableau feTableau ssprk3Tableau runTableau)

/-- Traverse the stage output so that a failed or unused cell cannot certify a point. -/
private def checkedStage {p : Nat} (values : Array (Operand p)) :
    Except Interval.Failure (Array (Operand p)) :=
  values.mapM fun cell => cell.map Except.ok

private def shadowTableau (p : Nat) (method : Method) : ShuOsherTableau (Operand p) :=
  match method with
  | .forwardEuler => feTableau
  | .ssprk3 => ssprk3Tableau 0

def producerStep {p : Nat} (method : Method) (width time : Operand p)
    (old : Array (Operand p)) : Except Interval.Failure (Array (Operand p)) :=
  runTableau (shadowTableau p method) (T := Unit) (fun _ _ _ => ())
    (fun _ _ _ old => checkedStage (Method.sharedStep .forwardEuler width time old))
    (fun _ a left b right => checkedStage (axpby a left b right))
    () () old
def produce (p : Nat) (method : Method) (dx dt : ℚ) (center : Array ℤ) :
    Except Interval.Failure (Array ℤ) := do
  if p < 16 || p > 256 || center.isEmpty || center.size > 4096 then
    throw .resourceLimit
  let width ← constant p dx
  let time ← constant p dt
  let initial ← center.mapM (fromPoint p)
  let result ← producerStep method (.ok width) (.ok time) (initial.map Except.ok)
  result.mapM fun cell => cell.map Point.index

theorem produce_uses_shared_tableau {p : Nat} {method : Method} {dx dt : ℚ}
    {center points : Array ℤ} (accepted : produce p method dx dt center = .ok points) :
    ∃ width time initial output,
      constant p dx = .ok width ∧ constant p dt = .ok time ∧
      center.mapM (fromPoint p) = .ok initial ∧
      producerStep method (.ok width) (.ok time) (initial.map Except.ok) = .ok output ∧
      output.mapM (fun cell => cell.map Point.index) = .ok points := by
  unfold produce at accepted
  split at accepted
  · cases accepted
  · cases w : constant p dx with
    | error err => simp [w, bind, Except.bind] at accepted
    | ok width =>
      cases t : constant p dt with
      | error err => simp [w, t, bind, Except.bind] at accepted
      | ok time =>
        cases h : center.mapM (fromPoint p) with
        | error err => simp [w, t, h, bind, Except.bind] at accepted
        | ok initial =>
          cases s : producerStep method (.ok width) (.ok time) (initial.map Except.ok) with
          | error err => simp [w, t, h, s, bind, Except.bind] at accepted
          | ok output =>
            simp only [w, t, h, s, bind, Except.bind] at accepted
            exact ⟨width, time, initial, output, rfl, rfl, rfl, s, accepted⟩

open CFDLean.Time CFDLean.Burgers.Rusanov
open scoped BigOperators

private def weightedDist {n : Nat} (dx : ℚ) (u v : Fin n → ℝ) : ℝ :=
  (dx : ℝ) * l1Distance u v

private theorem weighted_triangle {n : Nat} {dx : ℚ} (hdx : 0 ≤ dx)
    (u v w : Fin n → ℝ) : weightedDist dx u w ≤ weightedDist dx u v + weightedDist dx v w := by
  simpa only [weightedDist, mul_add] using
    mul_le_mul_of_nonneg_left (E1.distance_triangle u v w) (show (0 : ℝ) ≤ dx by exact_mod_cast hdx)

private theorem sharedExact_eq {n : Nat} [NeZero n] (method : Method) (dx dt : ℚ)
    (state : Fin n → ℝ) :
    Interval.sharedBurgersExact method dx dt (Array.ofFn state) =
      Array.ofFn (Restart.realStep method dx dt state) := by
  rw [Interval.sharedBurgersExact, Method.sharedStep_eq]
  cases method
  · exact (represents_iff_eq_ofFn _ _).mp (eulerStepArray_refines _ _ (represents_ofFn _))
  · exact (represents_iff_eq_ofFn _ _).mp (ssprk3StepArray_refines _ _ (represents_ofFn _))

private def defectBound {n : Nat} (dx : ℚ) (box : Array Interval.Dyadic)
    (shape : box.size = n) (next : Fin n → ℚ) : ℚ :=
  dx * (List.ofFn fun i : Fin n => Interval.cellBound (next i) (getElem box i.val (by simp [shape]))).sum

private theorem defectBound_sound {n : Nat} {dx : ℚ} (hdx : 0 ≤ dx)
    {box : Array Interval.Dyadic} (shape : box.size = n)
    {state : Fin n → ℝ} (enclosed : Interval.Enclosed box (Array.ofFn state))
    (next : Fin n → ℚ) :
    weightedDist dx state (Restart.real next) ≤ (defectBound dx box shape next : ℝ) := by
  simp only [defectBound, weightedDist, Rat.cast_mul, List.sum_ofFn, Rat.cast_sum, l1Distance]
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hdx)
  apply Finset.sum_le_sum
  intro i _
  have hb := enclosed.cell i.val (by simp [shape]) (by simp)
  have hc : (getElem box i.val (by simp [shape])) |>.Contains (state i) := by
    simpa only [Array.getElem_ofFn] using hb
  simpa only [abs_sub_comm, Restart.real] using
    (Interval.cell_error_le (w := next i) hc)

private def checkDefect {n : Nat} [NeZero n] (method : Method) (p : Nat) (dxWord : Float)
    (dx dt : ℚ) (hdx : 0 ≤ dx) (center next : Fin n → ℚ) :
    Except Interval.Failure {bound : ℚ // weightedDist dx
      (Restart.realStep method dx dt (Restart.real center)) (Restart.real next) ≤ bound} := do
  let values := Array.ofFn center
  match checked : values.mapM Interval.singleton with
  | .error e => throw e
  | .ok initial =>
    let adapter := Interval.directBurgersAdapter method p dxWord dx
    match result : adapter.enclose dt initial with
    | .error e => throw e
    | .ok box =>
      if shape : box.size = n then
        have rel := Interval.mapM_sound checked
        have hinit : Interval.Enclosed initial (Array.ofFn (Restart.real center)) := by
          refine ⟨by simpa [values] using rel.size_eq.symm, ?_⟩
          intro i hi hj
          have hv : i < values.size := by simpa [values] using hj
          have includes := Interval.singleton_encloses values[i]
          rw [rel.cell i hv hi] at includes
          simpa [Interval.Encloses, values, Restart.real] using includes
        have sound : Interval.Enclosed box (Array.ofFn (Restart.realStep method dx dt (Restart.real center))) := by
          simpa only [sharedExact_eq] using Interval.directBurgersAdapter_sound method p dxWord dx hinit result
        return ⟨defectBound dx box shape next, defectBound_sound hdx shape sound next⟩
      else throw .shape

open scoped CFDLean.Exec.E1

inductive Failure where
  | norm | native (reason : Restart.Failure) | interval (reason : Interval.Failure)
  deriving DecidableEq, Repr

structure Rejection where
  reason : Failure
  step : Nat
  deriving DecidableEq, Repr

inductive NormClaim where
  | weightedL1 | unsupported
  deriving DecidableEq, Repr

structure Step where
  native : Restart.Record
  center : Array ℤ

structure Prefix where
  defect : ℚ
  radius : ℚ
  nativeDistance : ℚ
  total : ℚ
  deriving DecidableEq, Repr

private def makePrefix {n : Nat} (dx defect radius : ℚ) (native center : Fin n → ℚ) : Prefix :=
  let distance := dx * Restart.ratDistance native center
  ⟨defect, radius, distance, radius + distance⟩

private def decodeCenter (n p : Nat) (points : Array ℤ) : Fin n → ℚ :=
  fun i => decodePoint p (Restart.view n points i)

private def readCenter (n p : Nat) (points : Array ℤ) :
    Except Failure {center : Fin n → ℚ // points.size = n ∧ center = decodeCenter n p points} := do
  if shape : points.size = n then
    let _ ← (points.mapM (fromPoint p)).mapError Failure.interval
    return ⟨decodeCenter n p points, shape, rfl⟩
  else throw (.native .shape)

private def checkDomain {n : Nat} (method : Method) (dx dt A : ℚ)
    (center : Fin n → ℚ) : Except Restart.Failure {_ok : Unit // Restart.shared center A} := do
  let checked ← Restart.ensureShared center A
  let init := Array.ofFn center
  let fe := Method.sharedStep .forwardEuler dx dt
  let stages := match method with
    | .forwardEuler => #[fe init]
    | .ssprk3 => (FV.ssprk3Slots (0 : ℚ) fe axpby init).toArray
  for stage in stages do
    let _ ← Restart.ensureShared (Restart.view n stage) A
  return checked

private theorem contract {n : Nat} [NeZero n] (method : Method) {dx dt A : ℚ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hA : 0 ≤ A) (cfl : 4*A*dt ≤ dx)
    {q : Fin n → ℝ} {center : Fin n → ℚ}
    (qDomain : q ∈ Set.Icc (fun _ => -(A : ℝ)) (fun _ => (A : ℝ)))
    (centerDomain : Restart.shared center A) :
    weightedDist dx (Restart.realStep method dx dt q)
        (Restart.realStep method dx dt (Restart.real center)) ≤
      weightedDist dx q (Restart.real center) := by
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hdx.le)
  unfold Restart.realStep
  cases method
  · exact eulerStep_l1_contraction (finGrid n)
      (by exact_mod_cast hdx) (by exact_mod_cast hdt) (by exact_mod_cast cfl)
      qDomain (Restart.shared_real centerDomain)
  · exact ssprk3Step_l1_contraction (finGrid n)
      (by exact_mod_cast hdx) (by exact_mod_cast hdt) (by exact_mod_cast hA)
      (by exact_mod_cast cfl) qDomain (Restart.shared_real centerDomain)

/-- Every returned step bounds the native state at the next exact discrete prefix. -/
inductive PrefixSound {n : Nat} [NeZero n] (method : Method) (pGrid : Nat) (dxWord : Float)
    (dx budget : ℚ) : (Fin n → ℝ) → Array Float → (Fin n → ℚ) → ℚ → List Step → List Prefix → Prop
  | nil {q before oldCenter prior} : PrefixSound method pGrid dxWord dx budget q before oldCenter prior [] []
  | cons {q before oldCenter prior s tail p reports} (dt : ℚ)
      (timeDecoded : E1.value s.native.dt = some dt)
      (words : Restart.stageWords s.native.stages =
        Restart.stageWords (Restart.sharedNativeStages method dxWord s.native.dt before))
      (native : Restart.Frame n s.native.output) (center : Fin n → ℚ)
      (centerDecoded : s.center.size = n ∧ center = decodeCenter n pGrid s.center)
      (localDefect : weightedDist dx (Restart.realStep method dx dt (Restart.real oldCenter))
        (Restart.real center) ≤ p.defect)
      (accumulates : p.radius = RestartRadius.advance prior p.defect)
      (shadowBound : weightedDist dx (Restart.realStep method dx dt q) (Restart.real center) ≤ p.radius)
      (nativeDistance : p.nativeDistance = dx * Restart.ratDistance native.vec center)
      (total : p.total = p.radius + p.nativeDistance)
      (nativeBound : weightedDist dx (Restart.realStep method dx dt q) (Restart.real native.vec) ≤ p.total)
      (budgetOK : p.total ≤ budget)
      (rest : PrefixSound method pGrid dxWord dx budget (Restart.realStep method dx dt q)
        s.native.output center p.radius tail reports) :
      PrefixSound method pGrid dxWord dx budget q before oldCenter prior (s :: tail) (p :: reports)

private theorem nextRadius_sound {n : Nat} [NeZero n] (method : Method) {dx dt A r defect : ℚ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hA : 0 ≤ A) (cfl : 4*A*dt ≤ dx)
    {q : Fin n → ℝ} {center next : Fin n → ℚ}
    (qDomain : q ∈ Set.Icc (fun _ => -(A : ℝ)) (fun _ => (A : ℝ)))
    (centerDomain : Restart.shared center A)
    (previous : weightedDist dx q (Restart.real center) ≤ r)
    (localBound : weightedDist dx (Restart.realStep method dx dt (Restart.real center))
      (Restart.real next) ≤ defect) :
    weightedDist dx (Restart.realStep method dx dt q) (Restart.real next) ≤
      (RestartRadius.advance r defect : ℝ) :=
  RestartRadius.advance_sound (weightedDist dx) (weighted_triangle hdx.le)
    (Restart.realStep method dx dt q) (Restart.realStep method dx dt (Restart.real center))
    (Restart.real next) (qualifiedDistance := weightedDist dx q (Restart.real center))
    (B := 1) (L := 1) previous (by simp) (by simp) (by simp)
    (by simpa using contract method hdx hdt hA cfl qDomain centerDomain)
    localBound (by simp) le_rfl

private theorem nativeBound {n : Nat} {dx : ℚ} (hdx : 0 ≤ dx)
    {q : Fin n → ℝ} {native center : Fin n → ℚ} {r : ℚ}
    (shadowBound : weightedDist dx q (Restart.real center) ≤ r) :
    weightedDist dx q (Restart.real native) ≤ ((r + dx * Restart.ratDistance native center : ℚ) : ℝ) := by
  have symmetry : l1Distance (Restart.real center) (Restart.real native) =
      l1Distance (Restart.real native) (Restart.real center) := by
    unfold l1Distance
    apply Finset.sum_congr rfl
    intro i _
    exact abs_sub_comm _ _
  have triangle := weighted_triangle hdx q (Restart.real center) (Restart.real native)
  simp only [Rat.cast_add, Rat.cast_mul, Restart.cast_distance]
  exact triangle.trans (add_le_add shadowBound (by simpa only [weightedDist, symmetry] using le_rfl))

private def ScanSound {n : Nat} [NeZero n] (method : Method) (p : Nat) (dxWord : Float)
    (dx A budget : ℚ) (before : Array Float) (center : Fin n → ℚ) (r : ℚ)
    (steps : List Step) (reports : List Prefix) : Prop :=
  ∀ q : Fin n → ℝ, q ∈ Set.Icc (fun _ => -(A : ℝ)) (fun _ => (A : ℝ)) →
    weightedDist dx q (Restart.real center) ≤ r →
    PrefixSound method p dxWord dx budget q before center r steps reports

private def scan {n : Nat} [NeZero n] (method : Method) (p : Nat) (dxWord : Float)
    (dx A budget : ℚ) (hdx : 0 < dx) (hA : 0 ≤ A) (k : Nat)
    (before : Array Float) (center : Fin n → ℚ) (r : ℚ) (steps : List Step) :
    Except Rejection {reports : List Prefix //
      ScanSound method p dxWord dx A budget before center r steps reports} :=
  match steps with
  | [] => .ok ⟨[], fun _ _ _ => .nil⟩
  | s :: tail => do
    let reject := fun reason : Restart.Failure => Rejection.mk (.native reason) k
    match timeDecoded : E1.value s.native.dt with
    | none => throw (reject .nonfinite)
    | some dt =>
      if hdt : 0 ≤ dt then
        if cap : 4*A*dt ≤ dx then
          let expected := Restart.sharedNativeStages method dxWord s.native.dt before
          if s.native.stages.size ≠ (if method = .ssprk3 then 5 else 1) ∨
              s.native.stages.any (fun stage => stage.size ≠ n) then
            throw (reject .shape)
          if s.native.stages.any (fun stage => stage.any (!·.isFinite)) then
            throw (reject .nonfinite)
          if words : Restart.stageWords s.native.stages = Restart.stageWords expected then
            let native ← (Restart.decodeFrame n s.native.output).mapError reject
            let next ← (readCenter n p s.center).mapError (fun e => ⟨e, k⟩)
            let currentDomain ← (checkDomain method dx dt A center).mapError reject
            let _ ← (Restart.ensureShared next.val A).mapError reject
            let defect ← (checkDefect method p dxWord dx dt hdx.le center next.val).mapError
              (fun e => ⟨.interval e, k⟩)
            let radius := RestartRadius.advance r defect.val
            let report := makePrefix dx defect.val radius native.vec next.val
            if within : report.total ≤ budget then
              let rest ← scan method p dxWord dx A budget hdx hA (k+1)
                s.native.output next.val radius tail
              return ⟨report :: rest.val, by
                intro q qDomain previous
                have nextBound := nextRadius_sound method hdx hdt hA cap qDomain currentDomain.property
                  previous defect.property
                have cap' : 2*A*dt ≤ dx := (calc
                  2*A*dt ≤ 4*A*dt := by gcongr; norm_num
                  _ ≤ dx := cap)
                exact .cons dt timeDecoded words native next.val next.property defect.property rfl nextBound rfl rfl
                  (nativeBound hdx.le nextBound) within
                  (rest.property _ (Restart.halfCFL_mem method hdx hdt hA cap' qDomain) nextBound)⟩
            else throw (reject .errorBudget)
          else throw (reject .wordBinding)
        else throw (reject .cflCap)
      else throw (reject .invalidParameters)

structure Checked (method : Method) (p : Nat) (dxWord : Float) (budget : ℚ)
    (initial : Array Float) (initialPoints : Array ℤ) (steps : List Step) where
  dx : ℚ
  widthDecoded : E1.value dxWord = some dx
  positiveWidth : 0 < dx
  n : Nat
  nonzero : NeZero n
  first : Restart.Frame n initial
  center : Fin n → ℚ
  centersDecoded : initialPoints.size = n ∧ center = decodeCenter n p initialPoints
  initialReport : Prefix
  initialRadius : initialReport.radius = dx * Restart.ratDistance first.vec center
  initialDistance : initialReport.nativeDistance = dx * Restart.ratDistance first.vec center
  initialTotal : initialReport.total = initialReport.radius + initialReport.nativeDistance
  initialBudget : initialReport.total ≤ budget
  reports : List Prefix
  sound : @PrefixSound n nonzero method p dxWord dx budget (Restart.real first.vec) initial center initialReport.radius steps reports

def check (method : Method) (p : Nat) (claim : NormClaim) (dxWord : Float) (budget : ℚ)
    (coeffs : Array UInt64) (initial : Array Float) (initialPoints : Array ℤ) (steps : Array Step) :
    Except Rejection (Checked method p dxWord budget initial initialPoints steps.toList) := do
  if claim ≠ .weightedL1 then throw ⟨.norm, 0⟩
  let reject := fun reason : Restart.Failure => Rejection.mk (.native reason) 0
  let n := initial.size
  if p < 16 ∨ p > 256 ∨ n > 4096 ∨ steps.isEmpty ∨ steps.size > 4096 ∨ n*steps.size > 262144 then
    throw (reject .resourceLimit)
  if hn : n ≠ 0 then
    let _ : NeZero n := ⟨hn⟩
    match hx : E1.value dxWord with
    | none => throw (reject .nonfinite)
    | some dx =>
      if hdx : 0 < dx then
        if budget < 0 ∨ budget.num.natAbs ≥ 2^2048 ∨ budget.den ≥ 2^2048 then
          throw (reject .invalidParameters)
        if ¬ Restart.CoefficientsOK method coeffs then throw (reject .coefficientWords)
        let first ← (Restart.decodeFrame n initial).mapError reject
        let center ← (readCenter n p initialPoints).mapError (fun e => ⟨e, 0⟩)
        let a := Restart.maxAbs first.vec
        let _ ← (Restart.ensureShared center.val a).mapError reject
        let radius := dx * Restart.ratDistance first.vec center.val
        let initialReport := makePrefix dx 0 radius first.vec center.val
        if within : initialReport.total ≤ budget then
          let rest ← scan method p dxWord dx a budget hdx (Restart.maxAbs_nonneg _) 1 initial
            center.val radius steps.toList
          have starts : weightedDist dx (Restart.real first.vec) (Restart.real center.val) ≤ (radius : ℝ) := by
            simp only [weightedDist, radius, Rat.cast_mul, Restart.cast_distance]
            exact le_rfl
          return ⟨dx, hx, hdx, n, inferInstance, first, center.val, center.property, initialReport,
            rfl, rfl, rfl, within, rest.val,
            rest.property _ (Restart.shared_real (Restart.maxAbs_shared _)) starts⟩
        else throw (reject .errorBudget)
      else throw (reject .invalidParameters)
  else throw (reject .resourceLimit)

theorem check_sound {method : Method} {p : Nat} {claim : NormClaim} {dxWord : Float} {budget : ℚ}
    {coeffs : Array UInt64} {initial : Array Float} {initialPoints : Array ℤ} {steps : Array Step}
    {run : Checked method p dxWord budget initial initialPoints steps.toList}
    (_accepted : check method p claim dxWord budget coeffs initial initialPoints steps = .ok run) :
    E1.value dxWord = some run.dx ∧ initial.mapM E1.value = some run.first.rats ∧
      weightedDist run.dx (Restart.real run.first.vec) (Restart.real run.center) ≤ run.initialReport.radius ∧
      weightedDist run.dx (Restart.real run.first.vec) (Restart.real run.first.vec) ≤ run.initialReport.total ∧
      run.initialReport.total ≤ budget ∧
      @PrefixSound run.n run.nonzero method p dxWord run.dx budget (Restart.real run.first.vec)
        initial run.center run.initialReport.radius steps.toList run.reports := by
  have starts : weightedDist run.dx (Restart.real run.first.vec) (Restart.real run.center) ≤
      run.initialReport.radius := by
    rw [run.initialRadius, Rat.cast_mul, Restart.cast_distance]
    exact le_rfl
  refine ⟨run.widthDecoded, run.first.decoded, starts, ?_, run.initialBudget, run.sound⟩
  rw [run.initialTotal, run.initialDistance]
  exact nativeBound run.positiveWidth.le starts

end CFDLean.Exec.E1.Shadow
