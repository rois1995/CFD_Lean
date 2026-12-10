import CFDLean.Exec.FV.Contracts.C4Residual
import CFDLean.Exec.NonuniformRefinement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CFDLean.Exec.FV.Periodic1D.AdvectionDiffusion

noncomputable section

variable {n : Nat}

def leftWeight (width a κ dt : ℝ) : ℝ := (dt / width) * (max a 0 + κ / width)

def rightWeight (width a κ dt : ℝ) : ℝ := (dt / width) * (max (-a) 0 + κ / width)

theorem convex_form (width a κ time dt : ℝ) (positiveWidth : 0 < width)
    (source : ℝ → Fin n → ℝ) (u : Fin n → ℝ) (i : Fin n) :
    let l := leftWeight width a κ dt
    let r := rightWeight width a κ dt
    step width a κ source time dt u i =
      l * u (prevIdx i) + (1 - l - r) * u i + r * u (nextIdx i) + dt * source time i := by
  have previous := nextIdx_prevIdx i
  dsimp only
  rw [step_eq]
  simp only [gather_apply, convectiveFaces, diffusiveFaces, diffusion, previous, leftWeight, rightWeight]
  by_cases ha : 0 ≤ a
  · have hb : -a ≤ 0 := neg_nonpos.mpr ha
    simp only [ite_eq_left ha, max_eq_left ha, max_eq_right hb]
    field_simp [ne_of_gt positiveWidth] ; ring
  · have ha' : a ≤ 0 := le_of_lt (lt_of_not_ge ha)
    have hb : 0 ≤ -a := neg_nonneg.mpr ha'
    simp only [ite_eq_right ha, max_eq_right ha', max_eq_left hb]
    field_simp [ne_of_gt positiveWidth] ; ring

theorem joint_weights (width a κ dt : ℝ) (positiveWidth : 0 < width)
    (nonnegativeDiffusion : 0 ≤ κ) (nonnegativeTime : 0 ≤ dt)
    (cfl : dt * (|a| / width + 2 * κ / width^2) ≤ 1) :
    let l := leftWeight width a κ dt
    let r := rightWeight width a κ dt
    0 ≤ l ∧ 0 ≤ r ∧ 0 ≤ 1 - l - r ∧ l + (1 - l - r) + r = 1 := by
  let l := leftWeight width a κ dt
  let r := rightWeight width a κ dt
  have lnonneg : 0 ≤ l := by
    dsimp [l, leftWeight]
    positivity
  have rnonneg : 0 ≤ r := by
    dsimp [r, rightWeight]
    positivity
  have weights : l + r = dt * (|a| / width + 2 * κ / width^2) := by
    dsimp [l, r, leftWeight, rightWeight]
    by_cases ha : 0 ≤ a
    · rw [abs_of_nonneg ha, max_eq_left ha, max_eq_right (neg_nonpos.mpr ha)]
      field_simp [ne_of_gt positiveWidth] ; ring
    · have ha' : a ≤ 0 := le_of_lt (lt_of_not_ge ha)
      rw [abs_of_nonpos ha', max_eq_right ha', max_eq_left (neg_nonneg.mpr ha')]
      field_simp [ne_of_gt positiveWidth] ; ring
  have center : 0 ≤ 1 - l - r := by rw [← weights] at cfl; linarith
  exact ⟨lnonneg, rnonneg, center, by ring⟩


theorem interval (width a κ time dt : ℝ) (positiveWidth : 0 < width)
    (nonnegativeDiffusion : 0 ≤ κ) (nonnegativeTime : 0 ≤ dt)
    (cfl : dt * (|a| / width + 2 * κ / width^2) ≤ 1)
    (source : ℝ → Fin n → ℝ) (u : Fin n → ℝ) (i : Fin n) (m M smin smax : ℝ)
    (bounds : ∀ j, m ≤ u j ∧ u j ≤ M) (sources : ∀ j, smin ≤ source time j ∧ source time j ≤ smax) :
    m + dt*smin ≤ step width a κ source time dt u i ∧
      step width a κ source time dt u i ≤ M + dt*smax := by
  let l := leftWeight width a κ dt
  let r := rightWeight width a κ dt
  obtain ⟨lnonneg, rnonneg, center, _⟩ :=
    joint_weights width a κ dt positiveWidth nonnegativeDiffusion nonnegativeTime cfl
  rw [convex_form _ _ _ _ _ positiveWidth]
  change m + dt*smin ≤ l * u (prevIdx i) + (1-l-r) * u i + r * u (nextIdx i) + dt * source time i ∧
    l * u (prevIdx i) + (1-l-r) * u i + r * u (nextIdx i) + dt * source time i ≤ M + dt*smax
  constructor
  · have hl := mul_le_mul_of_nonneg_left (bounds (prevIdx i)).1 lnonneg
    have hc := mul_le_mul_of_nonneg_left (bounds i).1 center
    have hr := mul_le_mul_of_nonneg_left (bounds (nextIdx i)).1 rnonneg
    have hs := mul_le_mul_of_nonneg_left (sources i).1 nonnegativeTime
    linarith only [hl, hc, hr, hs]
  · have hl := mul_le_mul_of_nonneg_left (bounds (prevIdx i)).2 lnonneg
    have hc := mul_le_mul_of_nonneg_left (bounds i).2 center
    have hr := mul_le_mul_of_nonneg_left (bounds (nextIdx i)).2 rnonneg
    have hs := mul_le_mul_of_nonneg_left (sources i).2 nonnegativeTime
    linarith only [hl, hc, hr, hs]

end
end CFDLean.Exec.FV.Periodic1D.AdvectionDiffusion
