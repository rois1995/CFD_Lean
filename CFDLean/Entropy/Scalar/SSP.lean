import CFDLean.Entropy.Scalar.FullyDiscrete
import CFDLean.Time.SSP

/-! Convex entropy balances at the actual Forward Euler inputs of an SSP step. -/

namespace CFDLean.Scalar.FiniteVolume

open Periodic
open scoped BigOperators

theorem quadratic_blend_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b x y : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (weights : a + b = 1) :
    quadraticEntropy (a * x + b * y) ≤ a * quadraticEntropy x + b * quadraticEntropy y := by
  have loss : 0 ≤ a * b * (x - y)^2 / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (by norm_num)
  unfold quadraticEntropy
  have expand : (a*x + b*y)*(a*x + b*y)/2 =
      (a+b)*(a*(x*x/2)+b*(y*y/2)) - a*b*(x-y)^2/2 := by ring
  rw [expand, weights, one_mul]
  exact sub_le_self _ loss

variable {I : Type*} (g : Grid I) (dx dt : ℝ)

noncomputable def burgersSSPInput (u : I → ℝ) : I → ℝ :=
  (3/4 : ℝ) • u + (1/4 : ℝ) • burgersEntropyStep g dx dt (burgersEntropyStep g dx dt u)

noncomputable def burgersSSPRK2EntropyFlux (u : I → ℝ) (i : I) : ℝ :=
  (burgersEntropyFlux g u i + burgersEntropyFlux g (burgersEntropyStep g dx dt u) i) / 2

noncomputable def burgersSSPRK3EntropyFlux (u : I → ℝ) (i : I) : ℝ :=
  (burgersEntropyFlux g u i + burgersEntropyFlux g (burgersEntropyStep g dx dt u) i) / 6 +
    2 / 3 * burgersEntropyFlux g (burgersSSPInput g dx dt u) i

theorem burgersSSPRK2_cell (u : I → ℝ) (i : I) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (first : burgersEntropyCfl g dx dt u i)
    (second : burgersEntropyCfl g dx dt (burgersEntropyStep g dx dt u) i) :
    quadraticEntropy (Time.SSP.ssprk2 (burgersEntropyStep g dx dt) u i) - quadraticEntropy (u i) +
      (dt / dx) * (burgersSSPRK2EntropyFlux g dx dt u i -
        burgersSSPRK2EntropyFlux g dx dt u (g.prev i)) ≤ 0 := by
  have hFirst := burgersEntropyStep_cell g dx dt u i hdx hdt first
  have hSecond := burgersEntropyStep_cell g dx dt (burgersEntropyStep g dx dt u) i hdx hdt second
  have hBlend := quadratic_blend_le (1/2 : ℝ) (1/2) (u i)
    (burgersEntropyStep g dx dt (burgersEntropyStep g dx dt u) i)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [Time.SSP.ssprk2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, burgersSSPRK2EntropyFlux]
  linarith [hFirst, hSecond, hBlend]

theorem burgersSSPRK3_cell (u : I → ℝ) (i : I) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (first : burgersEntropyCfl g dx dt u i)
    (second : burgersEntropyCfl g dx dt (burgersEntropyStep g dx dt u) i)
    (third : burgersEntropyCfl g dx dt (burgersSSPInput g dx dt u) i) :
    quadraticEntropy (Time.SSP.ssprk3 (burgersEntropyStep g dx dt) u i) - quadraticEntropy (u i) +
      (dt / dx) * (burgersSSPRK3EntropyFlux g dx dt u i -
        burgersSSPRK3EntropyFlux g dx dt u (g.prev i)) ≤ 0 := by
  have hFirst := burgersEntropyStep_cell g dx dt u i hdx hdt first
  have hSecond := burgersEntropyStep_cell g dx dt (burgersEntropyStep g dx dt u) i hdx hdt second
  have hThird := burgersEntropyStep_cell g dx dt (burgersSSPInput g dx dt u) i hdx hdt third
  have hMiddle : quadraticEntropy (burgersSSPInput g dx dt u i) ≤
      (3/4 : ℝ) * quadraticEntropy (u i) +
        (1/4 : ℝ) * quadraticEntropy (burgersEntropyStep g dx dt (burgersEntropyStep g dx dt u) i) :=
    quadratic_blend_le (3/4 : ℝ) (1/4) (u i)
      (burgersEntropyStep g dx dt (burgersEntropyStep g dx dt u) i)
      (by norm_num) (by norm_num) (by norm_num)
  have hFinal := quadratic_blend_le (1/3 : ℝ) (2/3) (u i)
    (burgersEntropyStep g dx dt (burgersSSPInput g dx dt u) i)
    (by norm_num) (by norm_num) (by norm_num)
  change quadraticEntropy (1/3 * u i + 2/3 *
    burgersEntropyStep g dx dt (burgersSSPInput g dx dt u) i) - quadraticEntropy (u i) + _ ≤ 0
  unfold burgersSSPRK3EntropyFlux
  linarith [hFirst, hSecond, hThird, hMiddle, hFinal]

private noncomputable def massMap [Fintype I] (dx : ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun u => dx * ∑ i, u i
  map_add' u v := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

theorem burgersSSPRK2_mass [Fintype I] (u : I → ℝ) (hdx : dx ≠ 0) :
    dx * (∑ i, Time.SSP.ssprk2 (burgersEntropyStep g dx dt) u i) = dx * (∑ i, u i) :=
  Time.SSP.ssprk2_linear (burgersEntropyStep g dx dt) (massMap dx)
    (fun v => burgersEntropyStep_mass g dx dt v hdx) u

theorem burgersSSPRK3_mass [Fintype I] (u : I → ℝ) (hdx : dx ≠ 0) :
    dx * (∑ i, Time.SSP.ssprk3 (burgersEntropyStep g dx dt) u i) = dx * (∑ i, u i) :=
  Time.SSP.ssprk3_linear (burgersEntropyStep g dx dt) (massMap dx)
    (fun v => burgersEntropyStep_mass g dx dt v hdx) u

end CFDLean.Scalar.FiniteVolume
