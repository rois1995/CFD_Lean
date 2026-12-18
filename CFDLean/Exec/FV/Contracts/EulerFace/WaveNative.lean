import CFDLean.Exec.FV.Contracts.EulerFace.WaveBounds
import CFDLean.Exec.FV.Contracts.EulerFace.NativeCheck
import CFDLean.Exec.FV.Contracts.EulerFace.Thermodynamics

/-! Native selection of a verified upper wave estimate on the frozen ideal-gas domain. -/

namespace CFDLean.Exec.FV.Contracts.EulerFace

open CFDLean.Exec.E1.Interval
open Multidimensional (constant constant_fits evalNat_fits)
open scoped Multidimensional

def lineEndpointCoefficient (gamma : Float) (left right : FV1D.EulerState Float) : Float :=
  (FV1D.euler 1 2 gamma Float.abs Float.sqrt Scalar.max).speed left right

def cartesianEndpointCoefficient (gamma : Float) (area : Mesh2D.Area Float)
    (left right : Mesh2D.Euler.State Float) : Float :=
  Mesh2D.Euler.waveSpeed gamma Float.abs Float.sqrt max area left right

theorem endpoints_agree (gamma : Float) (face : Mesh2D.Area Float)
    (l r : FV1D.EulerState Float) (u v : Mesh2D.Euler.State Float) :
    lineEndpointCoefficient gamma l r = (FV1D.euler 1 2 gamma Float.abs Float.sqrt Scalar.max).speed l r ∧
      cartesianEndpointCoefficient gamma face u v =
        Mesh2D.Euler.waveSpeed gamma Float.abs Float.sqrt max face u v :=
  ⟨rfl, rfl⟩

structure NormalData where
  density : ℚ
  velocity : ℚ
  pressure : ℚ

def NormalData.primitive (data : NormalData) : Primitive 1 :=
  ⟨data.density, fun _ => data.velocity, data.pressure⟩

def normalData (g : ℚ) (normal : Mesh2D.Area ℚ) (u : Mesh2D.Euler.State ℚ) : NormalData :=
  ⟨u 0, Mesh2D.Euler.normalMomentum u normal / u 0, Mesh2D.Euler.pressure g u⟩

theorem normalData_pressure (g : ℚ) (normal : Mesh2D.Area ℚ) (u : Mesh2D.Euler.State ℚ) :
    (normalData g normal u).primitive.pressure = Mesh2D.Euler.pressure (g : ℝ) (castState u) := by
  simp [normalData, NormalData.primitive, Mesh2D.Euler.pressure, castState]

theorem normalData_velocity (g : ℚ) (normal : Mesh2D.Area ℚ) (u : Mesh2D.Euler.State ℚ) :
    (normalData g normal u).primitive.velocity 0 =
      Mesh2D.Euler.normalMomentum (castState u) (castArea normal) / (castState u) 0 := by
  simp [normalData, NormalData.primitive, Mesh2D.Euler.normalMomentum, castState, castArea]

inductive WaveRefusal where
  | gammaDomain
  | geometry
  | inadmissibleEndpoint
  | vacuum
  | ambiguousVacuum
  | pressureBudget
  | speedRounding
  | interval (reason : E1.Interval.Failure)
  deriving Repr

structure WaveEnclosure where
  trialPressure : ℚ
  pressureResidualLower : ℚ
  vacuumGapLower : ℚ
  radiusUpper : ℚ

structure WaveChoice where
  coefficient : Float
  effectiveSpeed : ℚ
  enclosure : WaveEnclosure

private def acoustic (p : Nat) (g : ℚ) (data : NormalData) : Eval p :=
  evalSqrt (constant p g * constant p data.pressure / constant p data.density)

private theorem acoustic_fits (p : Nat) (g : ℚ) (data : NormalData) :
    (acoustic p g data).Fits (data.primitive.soundSpeed g) := by
  rw [Primitive.soundSpeed_eq]
  exact evalSqrt_fits (Eval.fitsDiv (Eval.fitsMul (constant_fits p g) (constant_fits p data.pressure))
    (constant_fits p data.density))

private def gap (p : Nat) (g : ℚ) (l r : NormalData) : Eval p :=
  constant p 2 * (acoustic p g l + acoustic p g r) / (constant p g - constant p 1) -
    (constant p r.velocity - constant p l.velocity)

private theorem gap_fits (p : Nat) (g : ℚ) (l r : NormalData) : (gap p g l r).Fits
    (2 * (l.primitive.soundSpeed g + r.primitive.soundSpeed g) / ((g : ℝ) - 1) -
      (r.primitive.velocity 0 - l.primitive.velocity 0)) := by
  have one : (constant p 1).Fits (1 : ℝ) := by simpa using constant_fits p 1
  have two : (constant p 2).Fits (2 : ℝ) := by simpa using constant_fits p 2
  exact Eval.fitsSub (Eval.fitsDiv (Eval.fitsMul two (Eval.fitsAdd (acoustic_fits p g l)
    (acoustic_fits p g r))) (Eval.fitsSub (constant_fits p g) one))
    (Eval.fitsSub (constant_fits p r.velocity) (constant_fits p l.velocity))

private theorem scalarTwo_fits (p : Nat) : (Scalar.two : Eval p).Fits (Scalar.two : ℝ) := by
  change (constant p 2).Fits (2 : ℝ)
  simpa only [Rat.cast_ofNat] using constant_fits p 2

private def trial (p : Nat) (g : ℚ) (l r : NormalData) (pressure : ℚ) : Eval p :=
  let gamma := constant p g
  let upper := constant p pressure
  shockCurve evalSqrt gamma (constant p l.density) (constant p l.pressure) upper +
    shockCurve evalSqrt gamma (constant p r.density) (constant p r.pressure) upper +
      (constant p r.velocity - constant p l.velocity)

private theorem trial_fits (p : Nat) (g : ℚ) (l r : NormalData) (pressure : ℚ)
    (hl : l.pressure ≤ pressure) (hr : r.pressure ≤ pressure) :
    (trial p g l r pressure).Fits (pressureResidual g l.primitive r.primitive pressure) := by
  have left : l.primitive.pressure ≤ (pressure : ℝ) := Rat.cast_le.mpr hl
  have right : r.primitive.pressure ≤ (pressure : ℝ) := Rat.cast_le.mpr hr
  rw [pressureResidual_shock _ _ _ _ left right]
  have gamma := constant_fits p g
  have upper := constant_fits p pressure
  have one : (1 : Eval p).Fits (1 : ℝ) := evalNat_fits 1
  have two := scalarTwo_fits p
  have shock (w : NormalData) : (shockCurve evalSqrt (constant p g) (constant p w.density)
      (constant p w.pressure) (constant p pressure)).Fits
      (shockCurve Real.sqrt (g : ℝ) w.density w.pressure pressure) := by
    have rho := constant_fits p w.density
    have pr := constant_fits p w.pressure
    exact Eval.fitsMul (Eval.fitsSub upper pr) (evalSqrt_fits (Eval.fitsDiv
      (Eval.fitsDiv two (Eval.fitsMul (Eval.fitsAdd gamma one) rho))
      (Eval.fitsAdd upper (Eval.fitsMul (Eval.fitsDiv (Eval.fitsSub gamma one)
        (Eval.fitsAdd gamma one)) pr))))
  exact Eval.fitsAdd (Eval.fitsAdd (shock l) (shock r))
    (Eval.fitsSub (constant_fits p r.velocity) (constant_fits p l.velocity))

private def radius (p : Nat) (g : ℚ) (l r : NormalData) (pressure : ℚ) : Eval p :=
  let factor := fun w : NormalData => waveFactor evalSqrt (constant p g)
    (constant p w.pressure) (constant p pressure)
  Scalar.max (-constant p l.velocity + acoustic p g l * factor l)
    (constant p r.velocity + acoustic p g r * factor r)

private theorem radius_fits (p : Nat) (g : ℚ) (l r : NormalData) (pressure : ℚ) :
    (radius p g l r pressure).Fits (waveRadius g l.primitive r.primitive pressure) := by
  have gamma := constant_fits p g
  have upper := constant_fits p pressure
  have one : (1 : Eval p).Fits (1 : ℝ) := evalNat_fits 1
  have two := scalarTwo_fits p
  have factor (w : NormalData) :
      (waveFactor evalSqrt (constant p g) (constant p w.pressure) (constant p pressure)).Fits
        (waveFactor Real.sqrt (g : ℝ) w.pressure pressure) := by
    have zero : (0 : Eval p).Fits (0 : ℝ) := evalNat_fits 0
    exact evalSqrt_fits (Eval.fitsAdd one (Eval.fitsMul
      (Eval.fitsDiv (Eval.fitsAdd gamma one) (Eval.fitsMul two gamma))
      (Eval.fitsMax (Eval.fitsSub (Eval.fitsDiv upper (constant_fits p w.pressure)) one) zero)))
  exact Eval.fitsMax
    (Eval.fitsAdd (Eval.fitsNeg (constant_fits p l.velocity)) (Eval.fitsMul (acoustic_fits p g l) (factor l)))
    (Eval.fitsAdd (constant_fits p r.velocity) (Eval.fitsMul (acoustic_fits p g r) (factor r)))

private def positiveGap {p : Nat} (value : Eval p) : Except WaveRefusal E1.Interval.Dyadic :=
  (positiveBox value .inadmissibleEndpoint).mapError fun
    | .interval reason => .interval reason
    | .ambiguousAdmissibility => .ambiguousVacuum
    | _ => .vacuum

private theorem positiveGap_sound {p : Nat} {value : Eval p} {v : ℝ}
    (fit : value.Fits v) {bounds : E1.Interval.Dyadic} (success : positiveGap value = .ok bounds) :
    bounds.Contains v ∧ 0 < v := by
  unfold positiveGap at success
  cases h : positiveBox value .inadmissibleEndpoint with
  | error e => simp [h, Except.mapError] at success
  | ok e =>
    simp only [h, Except.mapError, Except.ok.injEq] at success
    subst e
    exact positiveBox_sound fit h

private def findPressure {p : Nat} (evaluate : ℚ → Eval p) (upper : ℚ) :
    Nat → Except WaveRefusal (ℚ × E1.Interval.Dyadic)
  | 0 => .error .pressureBudget
  | remaining + 1 => do
    let bounds ← (evaluate upper).result.mapError .interval
    if 0 ≤ bounds.lo then return (upper, bounds)
    findPressure evaluate (2 * upper) remaining

private theorem findPressure_sound {p : Nat} {eval : ℚ → Eval p} {exactResidual : ℚ → ℝ}
    {minimum upper : ℚ} (hmin : 0 ≤ minimum) (hu : minimum ≤ upper)
    (fits : ∀ q, minimum ≤ q → (eval q).Fits (exactResidual q)) {fuel : Nat}
    {result : ℚ × E1.Interval.Dyadic} (h : findPressure eval upper fuel = .ok result) :
    upper ≤ result.1 ∧ 0 ≤ (result.2.lo : ℝ) ∧ result.2.Contains (exactResidual result.1) := by
  induction fuel generalizing upper with
  | zero => cases h
  | succ fuel ih =>
    cases computed : (eval upper).result with
    | error err => simp [findPressure, computed, Except.mapError, bind, Except.bind] at h
    | ok bounds =>
      simp only [findPressure, computed, Except.mapError, bind, Except.bind] at h
      by_cases accept : 0 ≤ bounds.lo
      · simp only [accept, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        subst result
        have encloses : bounds.Contains (exactResidual upper) := by
          simpa [Eval.Fits, computed, Encloses] using fits upper hu
        exact ⟨le_rfl, by exact_mod_cast accept, encloses⟩
      · rw [ite_eq_right accept] at h
        have increased : upper ≤ 2 * upper := by linarith
        have run := ih (hu.trans increased) h
        exact ⟨increased.trans run.1, run.2⟩

private def readInterval {p : Nat} (x : Eval p) : Except WaveRefusal E1.Interval.Dyadic :=
  x.result.mapError .interval

def encloseWave (p : Nat) (g : ℚ) (l r : NormalData) : Except WaveRefusal WaveEnclosure := do
  unless 1 < g ∧ g ≤ 5 / 3 do throw .gammaDomain
  unless 0 < l.density ∧ 0 < r.density ∧ 0 < l.pressure ∧ 0 < r.pressure do
    throw .inadmissibleEndpoint
  let vacuum ← positiveGap (gap p g l r)
  let (upper, residual) ← findPressure (trial p g l r) (max l.pressure r.pressure) 25
  let waves ← readInterval (radius p g l r upper)
  return ⟨upper, residual.lo, vacuum.lo, waves.hi⟩

theorem encloseWave_sound (p : Nat) (g : ℚ) (l r : NormalData) {bounds : WaveEnclosure}
    (success : encloseWave p g l r = .ok bounds) :
    (1 < (g : ℝ) ∧ (g : ℝ) ≤ 5 / 3) ∧ l.primitive.Admissible ∧ r.primitive.Admissible ∧
      noVacuum g l.primitive r.primitive ∧
      l.primitive.pressure ≤ (bounds.trialPressure : ℝ) ∧
      r.primitive.pressure ≤ (bounds.trialPressure : ℝ) ∧
      0 ≤ (bounds.pressureResidualLower : ℝ) ∧
      (bounds.pressureResidualLower : ℝ) ≤ pressureResidual g l.primitive r.primitive bounds.trialPressure ∧
      waveRadius g l.primitive r.primitive bounds.trialPressure ≤ (bounds.radiusUpper : ℝ) := by
  unfold encloseWave at success
  by_cases gamma : 1 < g ∧ g ≤ 5 / 3
  · simp only [gamma] at success
    by_cases admissible : 0 < l.density ∧ 0 < r.density ∧ 0 < l.pressure ∧ 0 < r.pressure
    · simp only [admissible] at success
      obtain ⟨vacuum, vacuumOk, success⟩ := faceBind_ok success
      obtain ⟨⟨upper, residual⟩, pressureOk, success⟩ := faceBind_ok success
      obtain ⟨waves, waveOk, success⟩ := faceBind_ok success
      cases success
      have head : 0 ≤ max l.pressure r.pressure := admissible.2.2.1.le.trans (le_max_left _ _)
      have scan := findPressure_sound (eval := trial p g l r)
        (exactResidual := fun q => pressureResidual g l.primitive r.primitive q) head le_rfl
        (fun _ q => trial_fits p g l r _ ((le_max_left _ _).trans q) ((le_max_right _ _).trans q)) pressureOk
      have physicalGap := (positiveGap_sound (gap_fits p g l r) vacuumOk).2
      have radiusFit := radius_fits p g l r upper
      have radiusContained : waves.Contains (waveRadius g l.primitive r.primitive upper) := by
        unfold readInterval at waveOk
        cases result : (radius p g l r upper).result with
        | error reason => simp [result, Except.mapError] at waveOk
        | ok data =>
          simp only [result, Except.mapError, Except.ok.injEq] at waveOk
          subst waves
          simpa [Eval.Fits, result, Encloses] using radiusFit
      have gammaUpper : (g : ℝ) ≤ 5 / 3 := by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using
          (Rat.cast_le.mpr gamma.2 : (g : ℝ) ≤ ((5 / 3 : ℚ) : ℝ))
      exact ⟨⟨by exact_mod_cast gamma.1, gammaUpper⟩,
        ⟨Rat.cast_lt.mpr admissible.1, Rat.cast_lt.mpr admissible.2.2.1⟩,
        ⟨Rat.cast_lt.mpr admissible.2.1, Rat.cast_lt.mpr admissible.2.2.2⟩,
        sub_pos.mp physicalGap,
        Rat.cast_le.mpr ((le_max_left _ _).trans scan.1),
        Rat.cast_le.mpr ((le_max_right _ _).trans scan.1),
        scan.2.1, scan.2.2.1, radiusContained.2⟩
    · simp [admissible, throw, bind, Except.bind] at success
  · simp [gamma, throw, bind, Except.bind] at success

private def ceilingWord (bound : ℚ) (speed : Float) : Nat → Except WaveRefusal Float
  | 0 => .error .speedRounding
  | tries + 1 => do
    let some q := E1.value speed | throw .speedRounding
    if 0 < q ∧ bound ≤ q then return speed
    ceilingWord bound (Float.ofBits (speed.toBits + 1)) tries

private theorem ceilingWord_sound {bound : ℚ} {seed : Float} {tries : Nat} {chosen : Float}
    (success : ceilingWord bound seed tries = .ok chosen) :
    ∃ q, E1.value chosen = some q ∧ 0 < q ∧ bound ≤ q := by
  induction tries generalizing seed with
  | zero => cases success
  | succ tries ih =>
    cases decoded : E1.value seed with
    | none => simp [ceilingWord, decoded, throw] at success
    | some q =>
      by_cases good : 0 < q ∧ bound ≤ q
      · simp [ceilingWord, decoded, good, pure, Except.pure] at success
        subst chosen
        exact ⟨q, decoded, good.1, good.2⟩
      · simp only [ceilingWord, decoded, good, ↓reduceIte] at success
        exact ih success

def roundUpCoefficient (bound : ℚ) : Except WaveRefusal Float :=
  let estimate := Nat.toFloat bound.num.natAbs / Nat.toFloat bound.den
  ceilingWord bound estimate 4

theorem roundUpCoefficient_sound {bound : ℚ} {chosen : Float}
    (success : roundUpCoefficient bound = .ok chosen) :
    ∃ q, E1.value chosen = some q ∧ 0 < q ∧ bound ≤ q := ceilingWord_sound success

/-- The selected word scales the face transfer. Decode it again before claiming the bound. -/
def selectWaveBound (p : Nat) (data : FaceData) (length : ℚ) : Except WaveRefusal WaveChoice := do
  unless 0 < length ∧ data.normal.1 ^ (2 : Nat) + data.normal.2 ^ (2 : Nat) = 1 do throw .geometry
  let l := normalData data.gamma data.normal data.left
  let r := normalData data.gamma data.normal data.right
  let enclosure ← encloseWave p data.gamma l r
  let bound := enclosure.radiusUpper * length
  let coefficient ← roundUpCoefficient bound
  let some q := E1.value coefficient | throw .speedRounding
  return ⟨coefficient, q / length, enclosure⟩

theorem selectWaveBound_sound (p : Nat) (data : FaceData) (length : ℚ) {result : WaveChoice}
    (success : selectWaveBound p data length = .ok result) {root : ℝ}
    (physicalRoot : pressureResidual data.gamma
      (normalData data.gamma data.normal data.left).primitive
      (normalData data.gamma data.normal data.right).primitive root = 0) :
    (∃ q, E1.value result.coefficient = some q ∧ result.effectiveSpeed = q / length ∧ 0 < q) ∧
      waveRadius data.gamma (normalData data.gamma data.normal data.left).primitive
        (normalData data.gamma data.normal data.right).primitive root ≤ (result.effectiveSpeed : ℝ) := by
  unfold selectWaveBound at success
  by_cases geometry : 0 < length ∧ data.normal.1 ^ (2 : Nat) + data.normal.2 ^ (2 : Nat) = 1
  · simp only [geometry] at success
    obtain ⟨enclosure, boxed, success⟩ := faceBind_ok success
    obtain ⟨coefficient, rounded, success⟩ := faceBind_ok success
    obtain ⟨q, value, positive, dominates⟩ := roundUpCoefficient_sound rounded
    simp only [value, pure, Except.pure, Except.ok.injEq] at success
    subst result
    refine ⟨⟨q, value, rfl, positive⟩, ?_⟩
    obtain ⟨gamma, l, r, _, lp, rp, floor, residual, waves⟩ := encloseWave_sound p _ _ _ boxed
    have effective : (enclosure.radiusUpper : ℝ) ≤ ((q / length : ℚ) : ℝ) := by
      exact_mod_cast (le_div_iff₀ geometry.1).mpr dominates
    exact waveBound_sound gamma.1 l r lp rp physicalRoot (floor.trans residual) (waves.trans effective)
  · simp [geometry, throw, bind, Except.bind] at success

end CFDLean.Exec.FV.Contracts.EulerFace
