import CFDLean.Exec.FV.Contracts.EulerFace.WaveNative

/-! Scale the normal Riemann problem to the actual oriented area. -/

namespace CFDLean.Exec.FV.Contracts.EulerFace

open Mesh2D

def areaNormSquared (a : Area Rat) : Rat := a.1 * a.1 + a.2 * a.2

private def areaData (square : Rat) (w : NormalData) : NormalData :=
  { w with density := w.density / square }

/-- Changing density by the inverse square of a length scales the acoustic
and shock terms by that length. Pressure and its root retain physical units. -/
noncomputable def scaleNormalPrimitive (s : ℝ) (w : Primitive 1) : Primitive 1 :=
  ⟨w.density / s^2, fun i => s * w.velocity i, w.pressure⟩

private theorem scaleNormal_soundSpeed (s γ : ℝ) (w : Primitive 1) (hs : 0 < s) :
    (scaleNormalPrimitive s w).soundSpeed γ = s * w.soundSpeed γ := by
  rw [Primitive.soundSpeed_eq, Primitive.soundSpeed_eq]
  change Real.sqrt (γ * w.pressure / (w.density / s^2)) = s * Real.sqrt (γ * w.pressure / w.density)
  rw [div_div_eq_mul_div, mul_comm (γ * w.pressure) (s^2), mul_div_assoc]
  rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]

private theorem scaleNormal_shockCurve (s γ ρ p q : ℝ) (hs : 0 < s) :
    shockCurve Real.sqrt γ (ρ / s^2) p q = s * shockCurve Real.sqrt γ ρ p q := by
  unfold shockCurve
  have inside :
      2 / ((γ + 1) * (ρ / s^2)) / (q + (γ - 1) / (γ + 1) * p) =
        s^2 * (2 / ((γ + 1) * ρ) / (q + (γ - 1) / (γ + 1) * p)) := by
    simp only [← mul_div_assoc, div_div_eq_mul_div, mul_comm (2 : ℝ) (s^2)]
  change (q - p) * Real.sqrt (2 / ((γ + 1) * (ρ / s^2)) / (q + (γ - 1) / (γ + 1) * p)) =
    s * ((q - p) * Real.sqrt (2 / ((γ + 1) * ρ) / (q + (γ - 1) / (γ + 1) * p)))
  rw [inside, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  ring

theorem scaleNormal_pressureCurve (s γ : ℝ) (w : Primitive 1) (p : ℝ) (hs : 0 < s) :
    pressureCurve γ (scaleNormalPrimitive s w) p = s * pressureCurve γ w p := by
  by_cases upper : w.pressure ≤ p
  · simpa only [pressureCurve, scaleNormalPrimitive, upper, ↓reduceIte] using
      scaleNormal_shockCurve s γ w.density w.pressure p hs
  · unfold pressureCurve
    have same : (scaleNormalPrimitive s w).pressure = w.pressure := rfl
    simp only [same, upper, ↓reduceIte, scaleNormal_soundSpeed _ _ _ hs]
    ring

theorem scaleNormal_pressureResidual (s γ : ℝ) (l r : Primitive 1) (p : ℝ) (hs : 0 < s) :
    pressureResidual γ (scaleNormalPrimitive s l) (scaleNormalPrimitive s r) p =
      s * pressureResidual γ l r p := by
  simp only [pressureResidual, scaleNormal_pressureCurve _ _ _ _ hs]
  simp only [scaleNormalPrimitive]
  ring

theorem scaleNormal_radius (s γ : ℝ) (l r : Primitive 1) (p : ℝ) (hs : 0 < s) :
    waveRadius γ (scaleNormalPrimitive s l) (scaleNormalPrimitive s r) p =
      s * waveRadius γ l r p := by
  simp only [waveRadius, scaleNormal_soundSpeed _ _ _ hs]
  change max (-(s * l.velocity 0) + s * l.soundSpeed γ * waveFactor Real.sqrt γ l.pressure p)
      (s * r.velocity 0 + s * r.soundSpeed γ * waveFactor Real.sqrt γ r.pressure p) =
    s * max (-l.velocity 0 + l.soundSpeed γ * waveFactor Real.sqrt γ l.pressure p)
      (r.velocity 0 + r.soundSpeed γ * waveFactor Real.sqrt γ r.pressure p)
  rw [mul_max_of_nonneg _ _ hs.le]
  congr 1 <;> ring

/-- This selector returns the coefficient in the full-area transfer units.
No rounded unit normal or second multiplication by face length enters the check. -/
def selectAreaWaveBound (p : Nat) (data : FaceData) : Except WaveRefusal WaveChoice := do
  let square := areaNormSquared data.normal
  unless 0 < square do throw .geometry
  let l := areaData square (normalData data.gamma data.normal data.left)
  let r := areaData square (normalData data.gamma data.normal data.right)
  let enclosure ← encloseWave p data.gamma l r
  let coefficient ← roundUpCoefficient enclosure.radiusUpper
  let some q := E1.value coefficient | throw .speedRounding
  return ⟨coefficient, q, enclosure⟩

/-- The physical primitive has velocity along the actual unit normal. -/
noncomputable def unitPrimitive (length : ℝ) (w : NormalData) : Primitive 1 :=
  ⟨w.density, fun _ => (w.velocity : ℝ) / length, w.pressure⟩

theorem unitPrimitive_velocity (g : Rat) (area : Area Rat) (u : Mesh2D.Euler.State Rat)
    (length : ℝ) :
    (unitPrimitive length (normalData g area u)).velocity 0 =
      Mesh2D.Euler.normalMomentum (castState u)
        ((area.1 : ℝ) / length, (area.2 : ℝ) / length) / castState u 0 := by
  change (normalData g area u).primitive.velocity 0 / length = _
  rw [normalData_velocity]
  simp only [Mesh2D.Euler.normalMomentum, castArea]
  ring

private theorem areaData_primitive (square : Rat) (length : ℝ) (w : NormalData)
    (positive : 0 < length) (metric : (square : ℝ) = length^2) :
    (areaData square w).primitive = scaleNormalPrimitive length (unitPrimitive length w) := by
  have velocity : length * ((w.velocity : ℝ) / length) = (w.velocity : ℝ) := by
    field_simp [ne_of_gt positive]
  simp [NormalData.primitive, areaData, unitPrimitive, scaleNormalPrimitive, Rat.cast_div, metric, velocity]

/-- The decoded area coefficient bounds the length times the physical wave radius. -/
theorem selectAreaWaveBound_sound (p : Nat) (data : FaceData) {result : WaveChoice}
    (success : selectAreaWaveBound p data = .ok result) {root : ℝ}
    (length : ℝ) (positive : 0 < length) (metric : (areaNormSquared data.normal : ℝ) = length^2)
    (physicalRoot : pressureResidual data.gamma
      (unitPrimitive length (normalData data.gamma data.normal data.left))
      (unitPrimitive length (normalData data.gamma data.normal data.right)) root = 0) :
    (∃ q, E1.value result.coefficient = some q ∧ result.effectiveSpeed = q ∧ 0 < q) ∧
      length * waveRadius data.gamma
        (unitPrimitive length (normalData data.gamma data.normal data.left))
        (unitPrimitive length (normalData data.gamma data.normal data.right)) root ≤
      (result.effectiveSpeed : ℝ) := by
  unfold selectAreaWaveBound at success
  by_cases geometry : 0 < areaNormSquared data.normal
  · simp only [geometry] at success
    obtain ⟨enclosure, boxed, success⟩ := faceBind_ok success
    obtain ⟨coefficient, rounded, success⟩ := faceBind_ok success
    obtain ⟨q, value, hq, dominates⟩ := roundUpCoefficient_sound rounded
    simp only [value, pure, Except.pure, Except.ok.injEq] at success
    subst result
    refine ⟨⟨q, value, rfl, hq⟩, ?_⟩
    obtain ⟨gamma, l, r, _, lp, rp, floor, residual, waves⟩ := encloseWave_sound p _ _ _ boxed
    have rootScaled : pressureResidual (data.gamma : ℝ)
        (areaData (areaNormSquared data.normal) (normalData data.gamma data.normal data.left)).primitive
        (areaData (areaNormSquared data.normal) (normalData data.gamma data.normal data.right)).primitive root = 0 := by
      rw [areaData_primitive _ _ _ positive metric, areaData_primitive _ _ _ positive metric,
        scaleNormal_pressureResidual _ _ _ _ _ positive, physicalRoot, mul_zero]
    have bound := waveBound_sound gamma.1 l r lp rp rootScaled (floor.trans residual)
      (waves.trans (Rat.cast_le.mpr dominates))
    simpa only [areaData_primitive _ _ _ positive metric, scaleNormal_radius _ _ _ _ _ positive] using bound
  · simp [geometry, throw, bind, Except.bind] at success

end CFDLean.Exec.FV.Contracts.EulerFace
