import CFDLean.Exec.FV.EulerCompatibility
import CFDLean.Exec.E1.IntervalLimiter
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import CFDLean.Exec.FV.IndexedPeriodicFE

/-! Audited interval evaluation of the first-order uniform Euler kernel. -/

namespace CFDLean.Exec.E1.Interval

/-- Check the proposed square-root endpoints using only rational arithmetic. -/
def checkedSqrt (p : Nat) (x : Dyadic) (lo hi : ℚ) : Result :=
  if 0 ≤ lo ∧ lo ≤ hi ∧ lo ^ 2 ≤ x.lo ∧ x.hi ≤ hi ^ 2 then
    round p lo hi
  else .error .invalidParameters

theorem checkedSqrt_encloses (p : Nat) (x : Dyadic) (lo hi : ℚ) {v : ℝ} (hv : x.Contains v) :
    Encloses (checkedSqrt p x lo hi) (Real.sqrt v) := by
  unfold checkedSqrt
  split
  next h =>
    obtain ⟨hl, hlu, hlow, hhigh⟩ := h
    have low : (lo : ℝ) ^ 2 ≤ v := (by exact_mod_cast hlow : (lo : ℝ) ^ 2 ≤ (x.lo : ℝ)).trans hv.1
    have high : v ≤ (hi : ℝ) ^ 2 := hv.2.trans (by exact_mod_cast hhigh)
    have nonneg : 0 ≤ v := (sq_nonneg (lo : ℝ)).trans low
    apply round_encloses p
    · exact (Real.le_sqrt (by exact_mod_cast hl) nonneg).2 low
    · exact Real.sqrt_le_iff.2 ⟨by exact_mod_cast hl.trans hlu, high⟩
  · trivial

/-- The integer root proposes endpoints. The exact post-check establishes inclusion. -/
def sqrtInterval (p : Nat) (x : Dyadic) : Result :=
  if x.lo < 0 then .error .invalidParameters
  else
    let scale : ℚ := 2 ^ p
    let high := x.hi * scale ^ 2
    let loNum := Nat.sqrt (⌊x.lo * scale ^ 2⌋ : ℤ).toNat
    let hiNum := Nat.sqrt (⌊high⌋ : ℤ).toNat
    let upper := if (hiNum : ℚ) ^ 2 = high then hiNum else hiNum + 1
    checkedSqrt p x ((loNum : ℚ) / scale) ((upper : ℚ) / scale)

theorem sqrtInterval_encloses (p : Nat) {x : Dyadic} {v : ℝ} (hv : x.Contains v) :
    Encloses (sqrtInterval p x) (Real.sqrt v) := by
  unfold sqrtInterval
  split
  · trivial
  · exact checkedSqrt_encloses p x _ _ hv

def evalSqrt {p : Nat} (x : Eval p) : Eval p := ⟨x.result.bind (sqrtInterval p)⟩

theorem evalSqrt_fits {p : Nat} {x : Eval p} {v : ℝ} (hv : x.Fits v) :
    (evalSqrt x).Fits (Real.sqrt v) := by
  rcases x with ⟨e | x⟩
  · trivial
  · exact sqrtInterval_encloses p hv

open CFDLean.Exec.FV1D
open scoped CFDLean.Exec.E1.Interval

variable {p : Nat}

local instance (n : Nat) : OfNat (Eval p) n where
  ofNat := ⟨round p (n : ℚ) (n : ℚ)⟩

private def unary (f : Dyadic → Result) (x : Eval p) : Eval p :=
  ⟨x.result.bind f⟩

private def binary (f : Dyadic → Dyadic → Result) (x y : Eval p) : Eval p :=
  ⟨do
    let a ← x.result
    let b ← y.result
    f a b⟩

private def constant (p : Nat) (q : ℚ) : Eval p := ⟨round p q q⟩

private theorem unary_fits {f : Dyadic → Result} {g : ℝ → ℝ}
    (hf : ∀ i a, i.Contains a → Encloses (f i) (g a)) {x : Eval p} {a : ℝ}
    (hx : x.Fits a) : (unary f x).Fits (g a) := by
  rcases x with ⟨e | i⟩
  · trivial
  · exact hf i a hx

private theorem binary_fits {f : Dyadic → Dyadic → Result} {g : ℝ → ℝ → ℝ}
    (hf : ∀ i j a b, i.Contains a → j.Contains b → Encloses (f i j) (g a b))
    {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (binary f x y).Fits (g a b) := by
  rcases x with ⟨e | i⟩
  · trivial
  · rcases y with ⟨e | j⟩
    · trivial
    · exact hf i j a b hx hy

private theorem add_fits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (x+y).Fits (a+b) := binary_fits (fun _ _ _ _ => add_encloses p) hx hy
private theorem sub_fits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (x-y).Fits (a-b) := binary_fits (fun _ _ _ _ => sub_encloses p) hx hy
private theorem mul_fits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (x*y).Fits (a*b) := binary_fits (fun _ _ _ _ => mul_encloses p) hx hy
private theorem div_fits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (x/y).Fits (a/b) := binary_fits (fun _ _ _ _ => div_encloses p) hx hy
private theorem abs_fits {x : Eval p} {a : ℝ} (hx : x.Fits a) :
    (Scalar.abs x).Fits |a| := unary_fits (fun _ _ => absolute_encloses p) hx
private theorem max_fits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (Scalar.max x y).Fits (max a b) := binary_fits (fun _ _ _ _ => maximum_encloses p) hx hy

private theorem constant_fits (p : Nat) (q : ℚ) : (constant p q).Fits (q : ℝ) :=
  round_encloses p le_rfl le_rfl

private theorem one_fits : (1 : Eval p).Fits (1 : ℝ) := by
  change (constant p 1).Fits (1 : ℝ)
  simpa only [Rat.cast_one] using constant_fits p 1

private theorem two_fits : (Scalar.two : Eval p).Fits (Scalar.two : ℝ) := by
  change (constant p 2).Fits (2 : ℝ)
  simpa only [Rat.cast_ofNat] using constant_fits p 2

private theorem half_fits : (Scalar.half : Eval p).Fits (Scalar.half : ℝ) := by
  change (constant p (1 / 2)).Fits (1 / 2 : ℝ)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using constant_fits p (1 / 2)

def eulerMargin : ℚ := 1 / 2 ^ 24

abbrev EulerFits (x : EulerState (Eval p)) (v : EulerState ℝ) : Prop :=
  ∀ c, (x c).Fits (v c)

private theorem pressure_fits {gamma : Eval p} {g : ℝ} {x : EulerState (Eval p)}
    {v : EulerState ℝ} (hg : gamma.Fits g) (hx : EulerFits x v) :
    (pressure 1 Scalar.two gamma x).Fits (pressure 1 Scalar.two g v) :=
  mul_fits (sub_fits hg one_fits)
    (sub_fits (hx 2) (div_fits (mul_fits (hx 1) (hx 1)) (mul_fits two_fits (hx 0))))

private def checkMargin (x : Eval p) : Except Failure Unit := do
  let d ← x.result
  if eulerMargin ≤ d.lo then pure () else throw .invalidParameters

private theorem checkMargin_sound {x : Eval p} {v : ℝ} (hx : x.Fits v)
    (h : checkMargin x = .ok ()) : (eulerMargin : ℝ) ≤ v := by
  rcases x with ⟨e | x⟩
  · contradiction
  change (if eulerMargin ≤ x.lo then Except.ok () else Except.error Failure.invalidParameters)
    = Except.ok () at h
  split at h
  next hm => exact (Rat.cast_le.mpr hm).trans hx.1
  · contradiction

/-- Audit both lower endpoints before evaluating a stage. -/
def auditEulerState (gamma : Eval p) (x : EulerState (Eval p)) : Except Failure Unit := do
  checkMargin (x 0)
  checkMargin (pressure 1 Scalar.two gamma x)

theorem auditEulerState_sound {gamma : Eval p} {g : ℝ}
    {x : EulerState (Eval p)} {v : EulerState ℝ} (hg : gamma.Fits g) (hx : EulerFits x v)
    (h : auditEulerState gamma x = .ok ()) :
    (eulerMargin : ℝ) ≤ v 0 ∧ (eulerMargin : ℝ) ≤ pressure 1 Scalar.two g v := by
  unfold auditEulerState at h
  cases hRho : checkMargin (x 0) with
  | error e => simp [hRho, bind, Except.bind] at h
  | ok r =>
    cases r
    simp only [hRho, bind, Except.bind] at h
    exact ⟨checkMargin_sound (hx 0) hRho, checkMargin_sound (pressure_fits hg hx) h⟩

private def intervalEulerModel (gamma : Eval p) : Model (Eval p) (EulerState (Eval p)) :=
  euler 1 Scalar.two gamma Scalar.abs evalSqrt Scalar.max

private noncomputable def realEulerModel (gamma : ℝ) : Model ℝ (EulerState ℝ) :=
  euler 1 Scalar.two gamma Scalar.abs Real.sqrt Scalar.max

theorem eulerSpeed_fits {gamma : Eval p} {g : ℝ} {x y : EulerState (Eval p)}
    {u v : EulerState ℝ} (hg : gamma.Fits g) (hx : EulerFits x u) (hy : EulerFits y v) :
    ((intervalEulerModel gamma).speed x y).Fits ((realEulerModel g).speed u v) :=
  let endpoint {a : EulerState (Eval p)} {b : EulerState ℝ} (h : EulerFits a b) :=
    add_fits (abs_fits (div_fits (h 1) (h 0)))
      (evalSqrt_fits (div_fits (mul_fits hg (pressure_fits hg h)) (h 0)))
  max_fits (endpoint hx) (endpoint hy)

private theorem flux_fits {gamma : Eval p} {g : ℝ} {x : EulerState (Eval p)}
    {u : EulerState ℝ} (hg : gamma.Fits g) (hx : EulerFits x u) :
    EulerFits ((intervalEulerModel gamma).flux x) ((realEulerModel g).flux u) := by
  have hp := pressure_fits hg hx
  have hv := div_fits (hx 1) (hx 0)
  intro c
  fin_cases c
  · exact hx 1
  · exact add_fits (mul_fits (hx 1) hv) hp
  · exact mul_fits (add_fits (hx 2) hp) hv

private theorem sharedFlux_fits {gamma : Eval p} {g : ℝ} {x y : EulerState (Eval p)}
    {u v : EulerState ℝ} (hg : gamma.Fits g) (hx : EulerFits x u) (hy : EulerFits y v) :
    EulerFits (FV.rusanov (FV1D.Compatibility.eulerProfileModel gamma evalSqrt (fun _ => true)) Scalar.half 1 x y)
      (FV.rusanov (FV1D.Compatibility.eulerProfileModel g Real.sqrt (fun _ => true)) Scalar.half 1 u v) :=
  fun c => sub_fits (mul_fits half_fits (add_fits (flux_fits hg hx c) (flux_fits hg hy c)))
    (mul_fits (mul_fits (eulerSpeed_fits hg hx hy) half_fits) (sub_fits (hy c) (hx c)))

/-- The first-order uniform dispatch does not use either validity callback. -/
theorem firstOrderEuler_valid_irrelevant {α : Type} [Scalar α] [ScalarSign α] [∀ n, OfNat α n]
    (method : TimeIntegrator) (dx gamma dt : α) (sqrt : α → α) (f g : EulerState α → Bool)
    (u : Array (EulerState α)) :
    eulerStep .firstOrder method (.uniform dx) gamma sqrt f dt u =
      eulerStep .firstOrder method (.uniform dx) gamma sqrt g dt u := by
  cases method <;> rfl

private theorem eulerBlend_fits {a b : Eval p} {s t : ℝ} {xs ys : Array (EulerState (Eval p))}
    {us vs : Array (EulerState ℝ)} (ha : a.Fits s) (hb : b.Fits t)
    (hx : ArrayRel EulerFits xs us) (hy : ArrayRel EulerFits ys vs) :
    ArrayRel EulerFits (eulerBlend a xs b ys) (eulerBlend s us t vs) := by
  refine ⟨by simp [eulerBlend, hx.size_eq, hy.size_eq], ?_⟩
  intro i hi hj c
  unfold eulerBlend at hi hj ⊢
  have ha' : i < xs.size ∧ i < ys.size := by simpa only [Array.size_zipWith, Nat.lt_min] using hi
  have hb' : i < us.size ∧ i < vs.size := by simpa only [Array.size_zipWith, Nat.lt_min] using hj
  simp only [Array.getElem_zipWith]
  exact add_fits (mul_fits ha (hx.cell i ha'.1 hb'.1 c)) (mul_fits hb (hy.cell i ha'.2 hb'.2 c))

def Method.eulerIntegrator : Method → TimeIntegrator
  | .forwardEuler => .forwardEuler
  | .ssprk3 => .ssprk3

-- Cache the component values before the next stage reads them several times.
private def storeEuler {α : Type} (u : Array (EulerState α)) : Array (EulerState α) :=
  let values := u.map fun q => (#v[q 0, q 1, q 2] : Vector α 3)
  values.map fun q k => q[k]

private theorem storeEuler_eq {α : Type} (u : Array (EulerState α)) : storeEuler u = u := by
  apply Array.ext
  · simp [storeEuler]
  intro i hi hj
  unfold storeEuler at hi ⊢
  simp only [Array.getElem_map]
  funext k
  fin_cases k <;> rfl

private theorem bindOk {α β : Type} {result : Except Failure α}
    {next : α → Except Failure β} {out : β} (h : result.bind next = .ok out) :
    ∃ value, result = .ok value ∧ next value = .ok out := by
  cases result with
  | error e => contradiction
  | ok v => exact ⟨v, rfl, h⟩

private theorem auditEulerArray_admissible {gamma : Eval p} {g : ℝ} {u : Array (EulerState (Eval p))}
    {v : Array (EulerState ℝ)} {audits : Array Unit} (hg : gamma.Fits g) (h : ArrayRel EulerFits u v)
    (ha : u.mapM (auditEulerState gamma) = .ok audits) :
    ∀ i (hi : i < v.size), (eulerMargin : ℝ) ≤ v[i] 0 ∧
      (eulerMargin : ℝ) ≤ pressure 1 Scalar.two g v[i] := by
  have audit := mapM_sound ha
  intro i hi
  have hu : i < u.size := h.size_eq ▸ hi
  have hw : i < audits.size := audit.size_eq ▸ hu
  have checked := audit.cell i hu hw
  have trivialValue : audits[i] = () := Subsingleton.elim _ _
  rw [trivialValue] at checked
  exact auditEulerState_sound hg (h.cell i hu hi) checked

private theorem middleBlend_fits {xs ys : Array (EulerState (Eval p))}
    {us vs : Array (EulerState ℝ)} (hx : ArrayRel EulerFits xs us) (hy : ArrayRel EulerFits ys vs) :
    ArrayRel EulerFits (eulerBlend Scalar.threeQuarters xs Scalar.quarter ys)
      (eulerBlend Scalar.threeQuarters us Scalar.quarter vs) := by
  apply eulerBlend_fits _ _ hx hy
  · change (constant p (3/4)).Fits (3/4 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using constant_fits p (3/4)
  · change (constant p (1/4)).Fits (1/4 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using constant_fits p (1/4)

private theorem finalBlend_fits {xs ys : Array (EulerState (Eval p))}
    {us vs : Array (EulerState ℝ)} (hx : ArrayRel EulerFits xs us) (hy : ArrayRel EulerFits ys vs) :
    ArrayRel EulerFits (eulerBlend Scalar.third xs Scalar.twoThirds ys)
      (eulerBlend Scalar.third us Scalar.twoThirds vs) := by
  apply eulerBlend_fits _ _ hx hy
  · change (constant p (1/3)).Fits (1/3 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using constant_fits p (1/3)
  · change (constant p (2/3)).Fits (2/3 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using constant_fits p (2/3)

open CFDLean.Exec.FV1D.Compatibility

def sharedEulerFE {α : Type} [Scalar α] [∀ n, OfNat α n]
    (dx gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α)
    (u : Array (EulerState α)) : Array (EulerState α) :=
  eulerFirstOrderProfile (fun _ : Fin u.size => dx) gamma sqrt valid dt (fun i => u[i])

open FV in
private theorem sharedEulerFE_cell_direct {α : Type} [Scalar α] [∀ n, OfNat α n]
    (dx gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α)
    (u : Array (EulerState α)) (i : Fin u.size) :
    let model := eulerProfileModel gamma sqrt valid
    let transfer := FV.rusanov model Scalar.half
    (sharedEulerFE dx gamma sqrt valid dt u)[i.val]'(by simp [sharedEulerFE, eulerFirstOrderProfile]) =
      model.sub u[i] (model.scale (dt / dx)
        (model.sub (transfer 1 u[i] u[nextIdx i]) (transfer 1 u[prevIdx i] u[i]))) := by
  dsimp only
  let width : Fin u.size → α := fun _ => dx
  let model := eulerProfileModel gamma sqrt valid
  have trace (j : Fin u.size) (side : Bool) :
      lift (m := Periodic1D.mesh width 1) model (conservedComponents α 3) FV.firstOrder
        (fun k => #[k]) (Periodic1D.cellIndex width 1) (Periodic1D.incidenceIndex width 1)
        (fun k => u[k]) (j, side) = u[j] := by
    refine (Periodic1D.lift_pair width (1 : α) model (conservedComponents α 3)
      FV.firstOrder (fun k => #[k]) (fun k => u[k]) j side rfl).trans ?_
    simp [FV.firstOrder, conservedComponents]
  simp only [sharedEulerFE, eulerFirstOrderProfile, Array.getElem_ofFn, Internal.periodicStep,
    Internal.periodicOperator, Internal.advanceProfile, advanceFV, fvOperator, Internal.fvResidualProfile,
    Internal.assemble, Periodic1D.gather_apply, transfers, facePair]
  change model.sub u[i] (model.scale (dt / dx) (model.sub
    ((Internal.rusanovProfile .fv1d model (conservedComponents α 3) Scalar.half) 1 _ _)
    ((Internal.rusanovProfile .fv1d model (conservedComponents α 3) Scalar.half) 1 _ _))) = _
  rw [trace, trace, trace, trace, nextOfPrevious]
  rfl

/-- First-order Euler selection does not consult the mean-validity callback. -/
theorem sharedEulerFE_valid {α : Type} [Scalar α] [∀ n, OfNat α n]
    (dx gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α)
    (u : Array (EulerState α)) :
    sharedEulerFE dx gamma sqrt valid dt u = sharedEulerFE dx gamma sqrt (fun _ => true) dt u := by
  apply Array.ext
  · simp [sharedEulerFE, eulerFirstOrderProfile]
  · intro j hj hk
    have hu : j < u.size := by simpa [sharedEulerFE, eulerFirstOrderProfile] using hj
    change (sharedEulerFE dx gamma sqrt valid dt u)[(⟨j, hu⟩ : Fin u.size).val] =
      (sharedEulerFE dx gamma sqrt (fun _ => true) dt u)[(⟨j, hu⟩ : Fin u.size).val]
    rw [sharedEulerFE_cell_direct dx gamma sqrt valid dt u ⟨j, hu⟩,
      sharedEulerFE_cell_direct dx gamma sqrt (fun _ => true) dt u ⟨j, hu⟩]
    rfl

private theorem sharedEulerFE_fits {dx gamma dt : Eval p} {x g t : ℝ}
    {u : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)}
    (hdx : dx.Fits x) (hg : gamma.Fits g) (hdt : dt.Fits t) (h : ArrayRel EulerFits u v) :
    ArrayRel EulerFits
      (sharedEulerFE dx gamma evalSqrt (fun _ => true) dt u)
      (sharedEulerFE x g Real.sqrt (fun _ => true) t v) := by
  refine ⟨by simpa [sharedEulerFE, eulerFirstOrderProfile] using h.size_eq, ?_⟩
  intro i hi hj c
  have ui : i < u.size := by simpa [sharedEulerFE, eulerFirstOrderProfile] using hi
  have vj : i < v.size := by simpa [sharedEulerFE, eulerFirstOrderProfile] using hj
  let a : Fin u.size := ⟨i, ui⟩
  let b : Fin v.size := ⟨i, vj⟩
  have hp : (i + u.size - 1) % u.size < v.size := by rw [← h.size_eq]; exact pred_mod_lt a
  have hn : (i + 1) % u.size < v.size := by rw [← h.size_eq]; exact succ_mod_lt a
  have center := h.cell i ui vj
  have left := h.cell _ (pred_mod_lt a) hp
  have right := h.cell _ (succ_mod_lt a) hn
  rw [sharedEulerFE_cell_direct dx gamma evalSqrt _ dt u a,
    sharedEulerFE_cell_direct x g Real.sqrt _ t v b]
  have prevEq : (i + u.size - 1) % u.size = (i + v.size - 1) % v.size := by rw [h.size_eq]
  have succEq : (i + 1) % u.size = (i + 1) % v.size := by rw [h.size_eq]
  have leftEq : v[(i + u.size - 1) % u.size] = v[(i + v.size - 1) % v.size]'(pred_mod_lt b) := by
    have e : (⟨_, hp⟩ : Fin v.size) = ⟨_, pred_mod_lt b⟩ := Fin.ext prevEq
    exact congrArg (fun j : Fin v.size => v[j]) e
  have rightEq : v[(i + 1) % u.size] = v[(i + 1) % v.size]'(succ_mod_lt b) := by
    have e : (⟨_, hn⟩ : Fin v.size) = ⟨_, succ_mod_lt b⟩ := Fin.ext succEq
    exact congrArg (fun j : Fin v.size => v[j]) e
  rw [leftEq] at left
  rw [rightEq] at right
  exact sub_fits (center c) (mul_fits (div_fits hdt hdx)
    (sub_fits (sharedFlux_fits hg center right c) (sharedFlux_fits hg left center c)))

private def sharedEulerFEIndexed {α : Type} [Scalar α] [∀ n, OfNat α n]
    (dx gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α)
    (u : Array (EulerState α)) : Array (EulerState α) :=
  let width (_ : Fin u.size) := dx
  let model := eulerProfileModel gamma sqrt valid
  let components := FV.conservedComponents α 3
  FV.Periodic1D.advanceIndexedArray .fv1d width 1 model components FV.firstOrder
    (fun i => #[i]) Scalar.half 0 dt (fun i => u[i])

@[csimp] theorem sharedEulerFE_compiled : @sharedEulerFE = @sharedEulerFEIndexed := by
  funext α scalar numeral dx gamma sqrt valid dt u
  unfold sharedEulerFE eulerFirstOrderProfile sharedEulerFEIndexed
  rw [FV.Periodic1D.advanceIndexedArray_eq]
  rfl

theorem sharedEulerFE_eq {α : Type} [Scalar α] [ScalarSign α] [∀ n, OfNat α n]
    (dx gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α)
    (u : Array (EulerState α)) :
    sharedEulerFE dx gamma sqrt valid dt u =
      eulerForwardEuler .firstOrder (.uniform dx) gamma sqrt valid dt u :=
  (eulerForwardEuler_eqGeneric .firstOrder (.uniform dx) gamma sqrt valid dt u).symm

def sharedEulerStep {α : Type} [Scalar α] [∀ n, OfNat α n]
    (method : Method) (dx gamma : α) (sqrt : α → α) (dt : α)
    (u : Array (EulerState α)) : Array (EulerState α) :=
  runLegacySchedule method.eulerIntegrator (sharedEulerFE dx gamma sqrt (fun _ => true) dt) eulerBlend u

-- Materialize each stage before later FE actions read its components.
private def sharedEulerStepStored {α : Type} [Scalar α] [∀ n, OfNat α n]
    (method : Method) (dx gamma : α) (sqrt : α → α) (dt : α)
    (u : Array (EulerState α)) : Array (EulerState α) :=
  runLegacySchedule method.eulerIntegrator
    (fun s => storeEuler (sharedEulerFE dx gamma sqrt (fun _ => true) dt s))
    (fun a left b right => storeEuler (eulerBlend a left b right)) u

@[csimp] theorem sharedEulerStep_compiled : @sharedEulerStep = @sharedEulerStepStored := by
  funext α scalar numeral method dx gamma sqrt dt u
  unfold sharedEulerStep sharedEulerStepStored
  simp only [storeEuler_eq]

theorem sharedEulerStep_eq {α : Type} [Scalar α] [ScalarSign α] [∀ n, OfNat α n]
    (method : Method) (dx gamma : α) (sqrt : α → α) (dt : α)
    (u : Array (EulerState α)) :
    sharedEulerStep method dx gamma sqrt dt u =
      eulerStep .firstOrder method.eulerIntegrator (.uniform dx) gamma sqrt (fun _ => true) dt u :=
  (eulerStep_eqGeneric .firstOrder method.eulerIntegrator (.uniform dx) gamma sqrt (fun _ => true) dt u).symm

def sharedEulerStage (dx gamma dt : Eval p) (u : Array (EulerState (Eval p))) :
    Except Failure (Array (EulerState (Eval p))) := do
  let _ ← u.mapM (auditEulerState gamma)
  pure (storeEuler (sharedEulerFE dx gamma evalSqrt (fun _ => true) dt u))

def sharedAuditedEulerStep (method : Method) (dx gamma dt : Eval p)
    (u : Array (EulerState (Eval p))) : Except Failure (Array (EulerState (Eval p))) :=
  let tab := match method with
    | .forwardEuler => FV.feTableau
    | .ssprk3 => FV.ssprk3Tableau (@Zero.zero (Eval p) Scalar.toZero)
  FV.runTableau tab (T := Unit) (fun _ _ _ => ())
    (fun _ _ _ => sharedEulerStage dx gamma dt)
    (fun _ a v b w => pure (storeEuler (eulerBlend a v b w))) () () u

theorem sharedEulerStage_admissible {dx gamma dt : Eval p} {g : ℝ}
    {u out : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)}
    (hg : gamma.Fits g) (h : ArrayRel EulerFits u v) (done : sharedEulerStage dx gamma dt u = .ok out) :
    ∀ i (hi : i < v.size), (eulerMargin : ℝ) ≤ v[i] 0 ∧
      (eulerMargin : ℝ) ≤ pressure 1 Scalar.two g v[i] := by
  obtain ⟨_, audited, _⟩ := bindOk done
  exact auditEulerArray_admissible hg h audited

private theorem sharedEulerStage_fits {dx gamma dt : Eval p} {x g t : ℝ}
    {u out : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)}
    (hdx : dx.Fits x) (hg : gamma.Fits g) (hdt : dt.Fits t) (h : ArrayRel EulerFits u v)
    (done : sharedEulerStage dx gamma dt u = .ok out) :
    ArrayRel EulerFits out (sharedEulerFE x g Real.sqrt (fun _ => true) t v) := by
  obtain ⟨_, _, eq⟩ := bindOk done
  change Except.ok (storeEuler (sharedEulerFE dx gamma evalSqrt (fun _ => true) dt u)) = .ok out at eq
  rw [← Except.ok.inj eq, storeEuler_eq]
  exact sharedEulerFE_fits hdx hg hdt h

theorem sharedAuditedEulerStep_fits {method : Method} {dx gamma dt : Eval p} {x g t : ℝ}
    {u out : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)}
    (hdx : dx.Fits x) (hg : gamma.Fits g) (hdt : dt.Fits t) (h : ArrayRel EulerFits u v)
    (done : sharedAuditedEulerStep method dx gamma dt u = .ok out) :
    ArrayRel EulerFits out (sharedEulerStep method x g Real.sqrt t v) := by
  cases method with
  | forwardEuler =>
    have observe : sharedAuditedEulerStep .forwardEuler dx gamma dt u = sharedEulerStage dx gamma dt u := by
      simp [sharedAuditedEulerStep, FV.runTableau, FV.runTableau.evaluate, FV.feTableau,
        Fin.cases, Fin.induction, Fin.induction.go]
      change id <$> sharedEulerStage dx gamma dt u = sharedEulerStage dx gamma dt u
      simp
    rw [observe] at done
    exact sharedEulerStage_fits hdx hg hdt h done
  | ssprk3 =>
    unfold sharedAuditedEulerStep at done
    rw [FV.ssprk3Tableau_autonomousM] at done
    obtain ⟨u1, h1, tail⟩ := bindOk done
    obtain ⟨u2, h2, tail⟩ := bindOk tail
    obtain ⟨midpoint, hmid, tail⟩ := bindOk tail
    change Except.ok (storeEuler (eulerBlend Scalar.threeQuarters u Scalar.quarter u2)) =
      .ok midpoint at hmid
    cases Except.ok.inj hmid
    obtain ⟨u3, h3, last⟩ := bindOk tail
    have hu1 := sharedEulerStage_fits hdx hg hdt h h1
    have hu2 := sharedEulerStage_fits hdx hg hdt hu1 h2
    have mid : ArrayRel EulerFits
        (storeEuler (eulerBlend Scalar.threeQuarters u Scalar.quarter u2))
        (eulerBlend Scalar.threeQuarters v Scalar.quarter
          (sharedEulerFE x g Real.sqrt (fun _ => true) t
            (sharedEulerFE x g Real.sqrt (fun _ => true) t v))) := by
      rw [storeEuler_eq]
      exact middleBlend_fits h hu2
    have hu3 := sharedEulerStage_fits hdx hg hdt mid h3
    change Except.ok (storeEuler (eulerBlend Scalar.third u Scalar.twoThirds u3)) = .ok out at last
    rw [← Except.ok.inj last, storeEuler_eq]
    change ArrayRel EulerFits _ (eulerBlend Scalar.third v Scalar.twoThirds _)
    exact finalBlend_fits h hu3

/-- The existing pressure enclosure is independent of the trajectory selector. -/
theorem conservedEulerPressure_fits {gamma : Eval p} {g : ℝ} {x : EulerState (Eval p)}
    {v : EulerState ℝ} (hg : gamma.Fits g) (hx : EulerFits x v) :
    (pressure 1 Scalar.two gamma x).Fits (pressure 1 Scalar.two g v) :=
  pressure_fits hg hx

/-- Admissibility decisions in the lift are separate from the shared two-state transfer. -/
theorem conservedEulerTransfer_fits {gamma : Eval p} {g : ℝ} {x y : EulerState (Eval p)}
    {u v : EulerState ℝ} (hg : gamma.Fits g) (hx : EulerFits x u) (hy : EulerFits y v)
    (valid : EulerState (Eval p) → Bool) (exactValid : EulerState ℝ → Bool) :
    EulerFits (FV.rusanov (FV1D.Compatibility.eulerProfileModel gamma evalSqrt valid) Scalar.half 1 x y)
      (FV.rusanov (FV1D.Compatibility.eulerProfileModel g Real.sqrt exactValid) Scalar.half 1 u v) :=
  sharedFlux_fits hg hx hy

/-- The legacy line assembly calls the same Rusanov transfer with unit area. -/
theorem legacyEulerTransfer_fits {gamma : Eval p} {g : ℝ} {x y : EulerState (Eval p)}
    {u v : EulerState ℝ} (hg : gamma.Fits g) (hx : EulerFits x u) (hy : EulerFits y v) :
    EulerFits (FV.rusanov ((intervalEulerModel gamma).toShared x (fun _ => true)) Scalar.half () x y)
      (FV.rusanov ((realEulerModel g).toShared u (fun _ => true)) Scalar.half () u v) :=
  sharedFlux_fits hg hx hy

theorem conservedEulerBlend_fits {a b : Eval p} {s t : ℝ} {xs ys : Array (EulerState (Eval p))}
    {us vs : Array (EulerState ℝ)} (ha : a.Fits s) (hb : b.Fits t)
    (hx : ArrayRel EulerFits xs us) (hy : ArrayRel EulerFits ys vs) :
    ArrayRel EulerFits (eulerBlend a xs b ys) (eulerBlend s us t vs) :=
  eulerBlend_fits ha hb hx hy

end CFDLean.Exec.E1.Interval
