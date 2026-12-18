import CFDLean.Physics.Euler.Thermodynamics
import CFDLean.Exec.RealScalar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr

/-! Upper pressure and wave-speed bounds for the ideal-gas normal Riemann problem. -/

namespace CFDLean.Exec.FV.Contracts.EulerFace

/-- The two-shock expression is used only at or above the endpoint pressure. -/
def shockCurve {α : Type} [Scalar α] [OfNat α 1]
    (sqrt : α → α) (γ rho p upper : α) : α :=
  (upper - p) * sqrt ((Scalar.two / ((γ + 1) * rho)) /
    (upper + ((γ - 1) / (γ + 1)) * p))

/-- The factor multiplying the sound speed in the outer wave estimate. -/
def waveFactor {α : Type} [Scalar α] [OfNat α 1]
    (sqrt : α → α) (γ p upper : α) : α :=
  sqrt (1 + ((γ + 1) / (Scalar.two * γ)) * Scalar.max (upper / p - 1) 0)

noncomputable section

/-- The ideal-gas pressure curve in the normal Riemann solver, SPEED (3.3)–(3.4). -/
def pressureCurve (γ : ℝ) (W : Primitive 1) (p : ℝ) : ℝ :=
  if W.pressure ≤ p then shockCurve Real.sqrt γ W.density W.pressure p
  else 2 * W.soundSpeed γ / (γ - 1) *
    (Real.rpow (p / W.pressure) ((γ - 1) / (2 * γ)) - 1)

def pressureResidual (γ : ℝ) (l r : Primitive 1) (p : ℝ) : ℝ :=
  pressureCurve γ l p + pressureCurve γ r p + (r.velocity 0 - l.velocity 0)

def noVacuum (γ : ℝ) (l r : Primitive 1) : Prop :=
  r.velocity 0 - l.velocity 0 < 2 * (l.soundSpeed γ + r.soundSpeed γ) / (γ - 1)

/-- The outward extreme speeds of SPEED (3.7), evaluated at a pressure argument. -/
def waveRadius (γ : ℝ) (l r : Primitive 1) (p : ℝ) : ℝ :=
  max (-l.velocity 0 + l.soundSpeed γ * waveFactor Real.sqrt γ l.pressure p)
    (r.velocity 0 + r.soundSpeed γ * waveFactor Real.sqrt γ r.pressure p)

private theorem shockCurve_strict {γ rho p x y : ℝ} (hg : 1 < γ) (hd : 0 < rho)
    (hp : 0 < p) (hpx : p ≤ x) (hxy : x < y) :
    shockCurve Real.sqrt γ rho p x < shockCurve Real.sqrt γ rho p y := by
  let A : ℝ := 2 / ((γ + 1) * rho)
  let B : ℝ := ((γ - 1) / (γ + 1)) * p
  have Apos : 0 < A := by dsimp [A]; positivity
  have Bpos : 0 < B := by dsimp [B]; positivity
  have xpos : 0 < x + B := by linarith
  have ypos : 0 < y + B := by linarith
  have sx : 0 < Real.sqrt (x + B) := Real.sqrt_pos.mpr xpos
  have sy : 0 < Real.sqrt (y + B) := Real.sqrt_pos.mpr ypos
  have rootLt : Real.sqrt (x + B) < Real.sqrt (y + B) :=
    Real.sqrt_lt_sqrt xpos.le (add_lt_add_left hxy B)
  have reciprocals : (p + B) / Real.sqrt (y + B) < (p + B) / Real.sqrt (x + B) :=
    div_lt_div_of_pos_left (add_pos hp Bpos) sx rootLt
  have factor (t : ℝ) (ht : 0 < t + B) :
      shockCurve Real.sqrt γ rho p t = Real.sqrt A *
        (Real.sqrt (t + B) - (p + B) / Real.sqrt (t + B)) := by
    change (t - p) * Real.sqrt (A / (t + B)) = _
    rw [Real.sqrt_div Apos.le]
    have hs := Real.sqrt_pos.mpr ht
    have ratio : (t - p) / Real.sqrt (t + B) =
        Real.sqrt (t + B) - (p + B) / Real.sqrt (t + B) := by
      calc
        _ = (Real.sqrt (t + B) ^ 2 - (p + B)) / Real.sqrt (t + B) := by
          rw [Real.sq_sqrt ht.le]
          ring
        _ = _ := by
          rw [sub_div, pow_two, mul_div_assoc, div_self hs.ne', mul_one]
    rw [← ratio]
    ring
  rw [factor x xpos, factor y ypos]
  exact mul_lt_mul_of_pos_left (sub_lt_sub rootLt reciprocals) (Real.sqrt_pos.mpr Apos)

theorem pressureResidual_shock (γ p : ℝ) (l r : Primitive 1)
    (hl : l.pressure ≤ p) (hr : r.pressure ≤ p) :
    pressureResidual γ l r p =
      shockCurve Real.sqrt γ l.density l.pressure p +
        shockCurve Real.sqrt γ r.density r.pressure p + (r.velocity 0 - l.velocity 0) := by
  simp only [pressureResidual, pressureCurve, hl, hr, ↓reduceIte]

/-- A nonnegative residual at or above both pressures encloses the physical pressure root. -/
theorem pressureRoot_le_of_shockResidual {γ upper root : ℝ} (hg : 1 < γ)
    {l r : Primitive 1} (hl : l.Admissible) (hr : r.Admissible)
    (ul : l.pressure ≤ upper) (ur : r.pressure ≤ upper)
    (hroot : pressureResidual γ l r root = 0)
    (hsign : 0 ≤ pressureResidual γ l r upper) : root ≤ upper := by
  by_contra! h
  have rl := ul.trans h.le
  have rr := ur.trans h.le
  have inc := add_lt_add (shockCurve_strict hg hl.1 hl.2 ul h) (shockCurve_strict hg hr.1 hr.2 ur h)
  rw [pressureResidual_shock γ upper l r ul ur] at hsign
  rw [pressureResidual_shock γ root l r rl rr] at hroot
  linarith only [hsign, hroot, inc]

private theorem factor_mono {γ p x y : ℝ} (hg : 0 < γ) (hp : 0 < p) (hxy : x ≤ y) :
    waveFactor Real.sqrt γ p x ≤ waveFactor Real.sqrt γ p y := by
  change Real.sqrt (1 + ((γ + 1) / (2 * γ)) * max (x / p - 1) 0) ≤
    Real.sqrt (1 + ((γ + 1) / (2 * γ)) * max (y / p - 1) 0)
  apply Real.sqrt_le_sqrt
  gcongr

theorem waveRadius_mono {γ x y : ℝ} (hg : 1 < γ) {l r : Primitive 1}
    (hl : l.Admissible) (hr : r.Admissible) (hxy : x ≤ y) :
    waveRadius γ l r x ≤ waveRadius γ l r y := by
  unfold waveRadius
  exact max_le_max
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (factor_mono (zero_lt_one.trans hg) hl.2 hxy) (Primitive.soundSpeed_pos hg hl).le) _)
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (factor_mono (zero_lt_one.trans hg) hr.2 hxy) (Primitive.soundSpeed_pos hg hr).le) _)

/-- Use the SPEED (3.7)–(3.8) wave identification for the physical root; the upper trial uses only shock branches. -/
theorem waveBound_sound {γ upper root a : ℝ} {l r : Primitive 1} (hg : 1 < γ)
    (hl : l.Admissible) (hr : r.Admissible) (ul : l.pressure ≤ upper) (ur : r.pressure ≤ upper)
    (hroot : pressureResidual γ l r root = 0) (hsign : 0 ≤ pressureResidual γ l r upper)
    (rounded : waveRadius γ l r upper ≤ a) : waveRadius γ l r root ≤ a :=
  (waveRadius_mono hg hl hr (pressureRoot_le_of_shockResidual hg hl hr ul ur hroot hsign)).trans rounded

end
end CFDLean.Exec.FV.Contracts.EulerFace
