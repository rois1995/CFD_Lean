import CFDLean.Exec.E1.IntervalTrajectory
import CFDLean.Exec.FV1DUnifiedSSP
import CFDLean.Exec.RealScalarSign

/-! Audited interval evaluation of the existing uniform Burgers MUSCL kernels. -/
namespace CFDLean.Exec.E1.Interval

open CFDLean.Exec
open CFDLean.Exec.Scalar

variable {p : Nat}

scoped instance : ScalarSign (Eval p) where
  isPos x := match x.result with
    | .ok d => decide (0 < d.lo)
    | .error _ => false

/-- Audit an interval product before the kernel evaluates its Boolean sign. -/
def auditSign (x : Eval p) : Except Failure Unit := do
  let d ← x.result
  if positive d = .undecided then throw .undecidedSign

theorem auditSign_agrees {x : Eval p} {a : ℝ} (hf : x.Fits a)
    (ha : auditSign x = .ok ()) : ScalarSign.isPos x = ScalarSign.isPos a := by
  rcases x with ⟨e | d⟩
  · simp [auditSign, bind, Except.bind] at ha
  change d.Contains a at hf
  have hzeroLo : (Dyadic.mk 0 0 0 le_rfl).lo = 0 := by simp [Dyadic.lo]
  have hzeroHi : (Dyadic.mk 0 0 0 le_rfl).hi = 0 := by simp [Dyadic.hi]
  have hd : positive d = if 0 < d.lo then .yes else if d.hi ≤ 0 then .no else .undecided := by
    simp [positive, compareLT, hzeroLo, hzeroHi]
  have hs := positive_sound hf
  change decide (0 < d.lo) = decide (0 < a)
  by_cases hlo : 0 < d.lo
  · have hpos : 0 < a := by simpa [hd, hlo] using hs
    simp [hlo, hpos]
  by_cases hhi : d.hi ≤ 0
  · have hnonpos : ¬ 0 < a := by simpa [hd, hlo, hhi] using hs
    simp [hlo, hnonpos]
  simp [auditSign, bind, Except.bind, hd, hlo, hhi] at ha

def usesGuard : Limiter → Bool
  | .vanLeer | .vanAlbada => true
  | _ => false

private def guardAt (u : Array (Eval p)) (i : Fin u.size) : Eval p :=
  (u[i] - u[prevIdx i]) * (u[nextIdx i] - u[i])

/-- Every reconstructed face uses its owner's audited product, including across the periodic seam. -/
def audit (L : Limiter) (u : Array (Eval p)) : Except Failure (Array Unit) :=
  if usesGuard L then (Array.ofFn fun i : Fin u.size => guardAt u i).mapM auditSign
  else .ok #[]

private theorem audit_owner {L : Limiter} {u : Array (Eval p)} {out : Array Unit}
    (guarded : usesGuard L = true) (h : audit L u = .ok out) (i : Fin u.size) :
    auditSign (guardAt u i) = .ok () := by
  have hc := mapM_sound (by simpa [audit, guarded] using h :
    (Array.ofFn fun j : Fin u.size => guardAt u j).mapM auditSign = .ok out)
  have hi : i.val < (Array.ofFn fun j : Fin u.size => guardAt u j).size := by simp
  have hj : i.val < out.size := hc.size_eq ▸ hi
  have cell := hc.cell i.val hi hj
  simpa [Array.getElem_ofFn, Subsingleton.elim (out[i.val]'hj) ()] using cell

private theorem liftBinary {f : Dyadic → Dyadic → Result} {g : ℝ → ℝ → ℝ}
    (sound : ∀ i j a b, i.Contains a → j.Contains b → Encloses (f i j) (g a b))
    {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    Encloses (do let i ← x.result; let j ← y.result; f i j) (g a b) := by
  rcases x with ⟨e | i⟩
  · trivial
  rcases y with ⟨e | j⟩
  · trivial
  exact sound i j a b hx hy

private theorem addFits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (x+y).Fits (a+b) := liftBinary (fun _ _ _ _ => add_encloses p) hx hy
private theorem subFits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (x-y).Fits (a-b) := liftBinary (fun _ _ _ _ => sub_encloses p) hx hy
private theorem mulFits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (x*y).Fits (a*b) := liftBinary (fun _ _ _ _ => mul_encloses p) hx hy
private theorem divFits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (x/y).Fits (a/b) := liftBinary (fun _ _ _ _ => div_encloses p) hx hy
private theorem maxFits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (Scalar.max x y).Fits (Scalar.max a b) := liftBinary (fun _ _ _ _ => maximum_encloses p) hx hy
private theorem negFits {x : Eval p} {a : ℝ} (hx : x.Fits a) : (-x).Fits (-a) := by
  rcases x with ⟨e | i⟩
  · trivial
  exact neg_encloses p hx
private theorem absFits {x : Eval p} {a : ℝ} (hx : x.Fits a) :
    (Scalar.abs x).Fits (Scalar.abs a) := by
  rcases x with ⟨e | i⟩
  · trivial
  exact absolute_encloses p hx

private theorem constantFits (p : Nat) (q : ℚ) : Encloses (round p q q) (q : ℝ) :=
  round_encloses p le_rfl le_rfl
private theorem zeroFits (p : Nat) : (0 : Eval p).Fits (0 : ℝ) := by
  change Encloses (round p 0 0) (0 : ℝ)
  simpa only [Rat.cast_zero] using constantFits p 0
private theorem twoFits (p : Nat) : (Scalar.two : Eval p).Fits (Scalar.two : ℝ) := by
  change Encloses (round p 2 2) (2 : ℝ)
  simpa only [Rat.cast_ofNat] using constantFits p 2

/-- After a successful audit the repeated product at any owner chooses the exact sign
for every pair of real differences in its operand enclosures. -/
theorem audit_guard_agrees {L : Limiter} {u : Array (Eval p)} {out : Array Unit}
    (guarded : usesGuard L = true) (done : audit L u = .ok out) (i : Fin u.size)
    {a b : ℝ} (ha : (u[i] - u[prevIdx i]).Fits a) (hb : (u[nextIdx i] - u[i]).Fits b) :
    ScalarSign.isPos (guardAt u i) = ScalarSign.isPos (a*b) :=
  auditSign_agrees (mulFits ha hb) (audit_owner guarded done i)

private theorem minmodFits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (Scalar.minmod x y).Fits (Scalar.minmod a b) :=
  addFits (maxFits (zeroFits p) (scalar_min_encloses hx hy))
    (scalar_min_encloses (zeroFits p) (maxFits hx hy))

theorem limiterSlope_fits {L : Limiter} {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b)
    (guard : usesGuard L = true → ScalarSign.isPos (x*y) = ScalarSign.isPos (a*b)) :
    (limiterSlope L x y).Fits (limiterSlope L a b) := by
  have two := twoFits p
  have centered := divFits (addFits hx hy) two
  cases L with
  | none => exact centered
  | minmod => exact minmodFits hx hy
  | mc => exact minmodFits (minmodFits (mulFits two hx) (mulFits two hy)) centered
  | superbee => exact maxmodSame_encloses (minmodFits (mulFits two hx) hy) (minmodFits hx (mulFits two hy))
  | vanLeer =>
    simp only [limiterSlope, guard rfl]
    split <;> first | exact divFits (mulFits two (mulFits hx hy)) (addFits hx hy) | exact zeroFits p
  | vanAlbada =>
    simp only [limiterSlope, guard rfl]
    split
    · exact divFits (mulFits (mulFits hx hy) (addFits hx hy)) (addFits (mulFits hx hx) (mulFits hy hy))
    · exact zeroFits p

private theorem cellFits {u : Array (Eval p)} {v : Array ℝ} (h : EvalArray u v)
    (i : Fin u.size) (j : Fin v.size) (index : i.val = j.val) : u[i].Fits v[j] := by
  have hj : i.val < v.size := by simpa only [index] using j.isLt
  have cell := h.cell i.val i.isLt hj
  simpa only [Fin.getElem_fin, index] using cell

private theorem slopeAtFits {L : Limiter} {u : Array (Eval p)} {v : Array ℝ} {out : Array Unit}
    (h : EvalArray u v) (done : audit L u = .ok out) (i : Fin u.size) (j : Fin v.size)
    (index : i.val = j.val) : (limSlopeAt L u i).Fits (limSlopeAt L v j) := by
  have center := cellFits h i j index
  have left := cellFits h (prevIdx i) (prevIdx j) (by simp [prevIdx, index, h.size_eq])
  have right := cellFits h (nextIdx i) (nextIdx j) (by simp [nextIdx, index, h.size_eq])
  have a := subFits center left
  have b := subFits right center
  exact limiterSlope_fits a b (fun guarded => audit_guard_agrees guarded done i a b)

private theorem fluxFits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (Scalar.rusanov x y).Fits (Scalar.rusanov a b) :=
  let two := twoFits p
  subFits (divFits (addFits (divFits (mulFits hx hx) two) (divFits (mulFits hy hy) two)) two)
    (mulFits (divFits (maxFits (absFits hx) (absFits hy)) two) (subFits hy hx))

private theorem eulerFits {L : Limiter} {dx dt : Eval p} {x t : ℝ}
    {u : Array (Eval p)} {v : Array ℝ} {out : Array Unit}
    (hdx : dx.Fits x) (hdt : dt.Fits t) (h : EvalArray u v) (done : audit L u = .ok out) :
    EvalArray (limiterEulerStepArray L dx dt u) (limiterEulerStepArray L x t v) := by
  refine ⟨by simpa [limiterEulerStepArray] using h.size_eq, ?_⟩
  intro i hi hj
  have ui : i < u.size := by simpa [limiterEulerStepArray] using hi
  have vj : i < v.size := by simpa [limiterEulerStepArray] using hj
  let a : Fin u.size := ⟨i, ui⟩
  let b : Fin v.size := ⟨i, vj⟩
  have next : (nextIdx a).val = (nextIdx b).val := by simp [nextIdx, a, b, h.size_eq]
  have prev : (prevIdx a).val = (prevIdx b).val := by simp [prevIdx, a, b, h.size_eq]
  have center := cellFits h a b rfl
  have two := twoFits p
  have centerSlope := divFits (slopeAtFits h done a b rfl) two
  have plus := addFits center centerSlope
  have minus := subFits center centerSlope
  have right := subFits (cellFits h _ _ next) (divFits (slopeAtFits h done _ _ next) two)
  have left := addFits (cellFits h _ _ prev) (divFits (slopeAtFits h done _ _ prev) two)
  simpa only [limiterEulerStepArray, Array.getElem_ofFn, limFacePlus, limFaceMinus, a, b] using
    addFits center (mulFits hdt (divFits (negFits (subFits (fluxFits plus right) (fluxFits left minus))) hdx))

private theorem blendFits {a b : Eval p} {c d : ℝ} {xs ys : Array (Eval p)} {us vs : Array ℝ}
    (ha : a.Fits c) (hb : b.Fits d) (hx : EvalArray xs us) (hy : EvalArray ys vs) :
    EvalArray (axpby a xs b ys) (axpby c us d vs) := by
  refine ⟨by simp [axpby, hx.size_eq, hy.size_eq], ?_⟩
  intro i hi hj
  simp only [axpby, Array.size_zipWith, Nat.lt_min] at hi hj
  simpa only [axpby, Array.getElem_zipWith] using
    addFits (mulFits ha (hx.cell i hi.1 hj.1)) (mulFits hb (hy.cell i hi.2 hj.2))

open CFDLean.Exec.FV1D (TimeIntegrator burgersStep burgersStep_dispatch)

/-- Guard the existing Euler stage before it runs. The Eval carrier propagates consumed errors. -/
private def stage (L : Limiter) (dx dt : Eval p) (u : Array (Eval p)) :
    Except Failure (Array (Eval p)) := do
  let _ ← audit L u
  return limiterEulerStepArray L dx dt u

/-- Use the pinned Euler kernel and Shu–Osher blends at the original stage inputs. -/
def auditedStep (L : Limiter) (method : TimeIntegrator) (dx dt : Eval p) (u : Array (Eval p)) :
    Except Failure (Array (Eval p)) := do
  let first ← stage L dx dt u
  match method with
  | .forwardEuler => return first
  | .ssprk2 =>
    let second ← stage L dx dt first
    return axpby half u half second
  | .ssprk3 =>
    let second ← stage L dx dt first
    let thirdStage ← stage L dx dt (axpby threeQuarters u quarter second)
    return axpby third u twoThirds thirdStage

private theorem bindOk {α β : Type} {result : Except Failure α}
    {next : α → Except Failure β} {out : β} (h : result.bind next = .ok out) :
    ∃ a, result = .ok a ∧ next a = .ok out := by
  cases result <;> simp_all [Except.bind]

private theorem stage_eq {L : Limiter} {dx dt : Eval p} {u out : Array (Eval p)}
    (success : stage L dx dt u = .ok out) :
    ∃ checks, audit L u = .ok checks ∧ out = limiterEulerStepArray L dx dt u := by
  obtain ⟨checks, auditOk, output⟩ := bindOk success
  exact ⟨checks, auditOk, (Except.ok.inj output).symm⟩

private theorem stageFits {L : Limiter} {dx dt : Eval p} {x t : ℝ}
    {u out : Array (Eval p)} {v : Array ℝ} (hdx : dx.Fits x) (hdt : dt.Fits t) (h : EvalArray u v)
    (success : stage L dx dt u = .ok out) :
    EvalArray out (limiterEulerStepArray L x t v) := by
  obtain ⟨_, done, rfl⟩ := stage_eq success
  exact eulerFits hdx hdt h done

theorem auditedStep_eq {L : Limiter} {method : TimeIntegrator} {dx dt : Eval p}
    {u out : Array (Eval p)} (success : auditedStep L method dx dt u = .ok out) :
    out = match method with
      | .forwardEuler => limiterEulerStepArray L dx dt u
      | .ssprk2 => limiterSsprk2StepArray L dx dt u
      | .ssprk3 => limiterSsprk3StepArray L dx dt u := by
  obtain ⟨first, hfirst, tail⟩ := bindOk success
  obtain ⟨_, _, rfl⟩ := stage_eq hfirst
  cases method
  · exact (Except.ok.inj tail).symm
  · obtain ⟨_, hsecond, result⟩ := bindOk tail
    obtain ⟨_, _, rfl⟩ := stage_eq hsecond
    exact (Except.ok.inj result).symm
  · obtain ⟨_, hsecond, tail⟩ := bindOk tail
    obtain ⟨_, _, rfl⟩ := stage_eq hsecond
    obtain ⟨_, hthird, result⟩ := bindOk tail
    obtain ⟨_, _, rfl⟩ := stage_eq hthird
    exact (Except.ok.inj result).symm

theorem auditedStep_fits {L : Limiter} {method : TimeIntegrator} {dx dt : Eval p} {x t : ℝ}
    {u out : Array (Eval p)} {v : Array ℝ} (hdx : dx.Fits x) (hdt : dt.Fits t) (h : EvalArray u v)
    (success : auditedStep L method dx dt u = .ok out) :
    EvalArray out (burgersStep (.muscl L) method (.uniform x) t v) := by
  obtain ⟨first, hfirst, tail⟩ := bindOk success
  have firstFits := stageFits hdx hdt h hfirst
  rw [burgersStep_dispatch]
  cases method
  · exact (Except.ok.inj tail) ▸ firstFits
  · obtain ⟨_, hsecond, result⟩ := bindOk tail
    have halfFits : (half : Eval p).Fits (half : ℝ) := by
      change Encloses (round p (1/2) (1/2)) (1/2 : ℝ)
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using constantFits p (1/2)
    exact (Except.ok.inj result) ▸ blendFits halfFits halfFits h (stageFits hdx hdt firstFits hsecond)
  · obtain ⟨_, hsecond, tail⟩ := bindOk tail
    obtain ⟨_, hthird, result⟩ := bindOk tail
    have h₁ : (threeQuarters : Eval p).Fits (threeQuarters : ℝ) := by
      change Encloses (round p (3/4) (3/4)) (3/4 : ℝ)
      simpa only [Rat.cast_div, Rat.cast_ofNat] using constantFits p (3/4)
    have h₂ : (quarter : Eval p).Fits (quarter : ℝ) := by
      change Encloses (round p (1/4) (1/4)) (1/4 : ℝ)
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using constantFits p (1/4)
    have h₃ : (third : Eval p).Fits (third : ℝ) := by
      change Encloses (round p (1/3) (1/3)) (1/3 : ℝ)
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using constantFits p (1/3)
    have h₄ : (twoThirds : Eval p).Fits (twoThirds : ℝ) := by
      change Encloses (round p (2/3) (2/3)) (2/3 : ℝ)
      simpa only [Rat.cast_div, Rat.cast_ofNat] using constantFits p (2/3)
    have blend := blendFits h₁ h₂ h (stageFits hdx hdt firstFits hsecond)
    exact (Except.ok.inj result) ▸ blendFits h₃ h₄ h (stageFits hdx hdt blend hthird)

def musclPrecision : Nat := 80

private def intervalMusclStep (L : Limiter) (method : TimeIntegrator) (dx dt : ℚ)
    (box : Array Dyadic) : Except Failure (Array Dyadic) := do
  let x ← singleton dx
  let t ← singleton dt
  let out ← auditedStep L method (Eval.mk (p := musclPrecision) (.ok x)) (Eval.mk (.ok t))
    (box.map (fun d => Eval.mk (.ok d)))
  collect out

noncomputable def musclExact (L : Limiter) (method : TimeIntegrator) (dx dt : ℚ) (u : Array ℝ) :
    Array ℝ :=
  burgersStep (.muscl L) method (.uniform (dx : ℝ)) (dt : ℝ) u

def musclAdapter (L : Limiter) (method : TimeIntegrator) (dx : Float) (x : ℚ) : Adapter where
  native := burgersStep (.muscl L) method (.uniform dx)
  enclose := intervalMusclStep L method x

theorem musclAdapter_sound (L : Limiter) (method : TimeIntegrator) (dx : Float) (x : ℚ) :
    AdapterSound (musclAdapter L method dx x) (musclExact L method x) := by
  intro dt box state next contained success
  change intervalMusclStep L method x dt box = .ok next at success
  obtain ⟨dxBox, hdx, tail⟩ := bindOk success
  obtain ⟨dtBox, hdt, tail⟩ := bindOk tail
  obtain ⟨_, stageOk, collectOk⟩ := bindOk tail
  have hx := singleton_encloses x
  have ht := singleton_encloses dt
  rw [hdx] at hx
  rw [hdt] at ht
  have hbox : EvalArray (box.map (fun d => Eval.mk (p := musclPrecision) (.ok d))) state :=
    ⟨by simpa using contained.size_eq, fun i h₁ h₂ => by
      simpa [Eval.Fits, Encloses] using contained.cell i (by simpa using h₁) h₂⟩
  exact collect_sound (auditedStep_fits hx ht hbox stageOk) collectOk

private def coefficientWordsMatch (method : TimeIntegrator) : Bool :=
  match method with
  | .forwardEuler => true
  | .ssprk2 => (half : Float).toBits == 0x3fe0000000000000
  | .ssprk3 => E1.SSPRK3.kernelCoefficientWords == E1.SSPRK3.coefficientWords

private def checkMusclWidth (method : TimeIntegrator) (dx : Float) : Except Rejection ℚ :=
  match decode dx with
  | .error e => .error ⟨e, 0⟩
  | .ok x =>
    if x ≤ 0 then .error ⟨.invalidParameters, 0⟩
    else if coefficientWordsMatch method then .ok x
    else .error ⟨.wordBinding, 0⟩

def checkMuscl (L : Limiter) (method : TimeIntegrator) (count : Nat) (limits : Limits)
    (dx : Float) (initial : Array Float) (steps : Array Step) : Except Rejection (List Summary) := do
  let x ← checkMusclWidth method dx
  check (musclAdapter L method dx x) musclPrecision count limits initial steps

theorem checkMuscl_sound {L : Limiter} {method : TimeIntegrator} {count : Nat} {limits : Limits}
    {dx : Float} {initial : Array Float} {steps : Array Step} {reports : List Summary}
    (accepted : checkMuscl L method count limits dx initial steps = .ok reports) :
    ∃ x : ℚ, E1.value dx = some x ∧ 0 < x ∧
      ∃ (exactInitial : Array ℝ) (box : Array Dyadic) (rest : List Summary),
        ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial exactInitial ∧
        Enclosed box exactInitial ∧
        (∀ i (hi : i < box.size), box[i].lo = box[i].hi) ∧ reports = ⟨0, 0⟩ :: rest ∧
        TraceSound (musclAdapter L method dx x) (musclExact L method x) limits initial exactInitial
          box steps.toList rest := by
  unfold checkMuscl checkMusclWidth at accepted
  cases hdx : decode dx with
  | error e => simp [hdx, bind, Except.bind] at accepted
  | ok x =>
    by_cases h : x ≤ 0
    · simp [hdx, h, bind, Except.bind] at accepted
    cases hc : coefficientWordsMatch method
    · simp [hdx, h, hc, bind, Except.bind] at accepted
    · simp [hdx, h, hc, bind, Except.bind] at accepted
      exact ⟨x, decode_sound hdx, lt_of_not_ge h, check_sound (musclAdapter_sound L method dx x) accepted⟩

/-- Select the certificate scope from the same resolved mesh and reconstruction used by fv1d. -/
def musclScopeReason (burgers : Bool) (r : FV1D.ReconstructionOption Float) (mesh : FV1D.MeshOption Float) :
    Option String :=
  if !burgers then some "requires-burgers-model"
  else match mesh, r with
    | .explicit _, _ => some "requires-uniform-mesh"
    | .uniform _, .firstOrder => some "requires-muscl-reconstruction"
    | .uniform _, .wenoJS5 _ => some "weno-out-of-scope"
    | .uniform _, .muscl _ => none

theorem musclScopeReason_none_iff {burgers : Bool} {r : FV1D.ReconstructionOption Float}
    {mesh : FV1D.MeshOption Float} :
    musclScopeReason burgers r mesh = none ↔
      burgers = true ∧ ∃ (dx : Float) (L : Limiter), mesh = .uniform dx ∧ r = .muscl L := by
  cases burgers <;> cases r <;> cases mesh <;> simp [musclScopeReason]

end CFDLean.Exec.E1.Interval
