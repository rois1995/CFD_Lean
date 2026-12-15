import CFDLean.Entropy.Scalar.Burgers
import CFDLean.Schemes.Burgers.RusanovStability

/-! Quadratic entropy of a complete first-order Rusanov Forward Euler step. -/

namespace CFDLean.Scalar.FiniteVolume

open CFDLean.Burgers Periodic
open scoped BigOperators

variable {I : Type*}

def quadraticEntropy {K : Type*} [Mul K] [Div K] [OfNat K 2] (u : K) : K :=
  u * u / 2

noncomputable def burgersEntropyFlux (g : Grid I) (u : I → ℝ) (i : I) : ℝ :=
  entropyFlux g entropyVariable entropyPotential Rusanov.numericalFlux u i

theorem burgersEntropyFlux_constant (g : Grid I) (c : ℝ) (i : I) :
    burgersEntropyFlux g (fun _ => c) i = entropyFluxFunction c := by
  rw [burgersEntropyFlux, entropyFlux_constant g entropyVariable entropyPotential
    law Rusanov.numericalFlux Rusanov.consistent, entropyPotential_eq]
  change entropyVariable c * physicalFlux c -
    (entropyVariable c * physicalFlux c - entropyFluxFunction c) = entropyFluxFunction c
  ring

noncomputable def burgersEntropyStep (g : Grid I) (dx dt : ℝ) (u : I → ℝ) : I → ℝ :=
  Time.ForwardEuler.step dt (rhs g dx Rusanov.numericalFlux) u

/-- The factor on both incident faces uses the first-order cell means. -/
noncomputable def burgersEntropyCfl (g : Grid I) (dx dt : ℝ) (u : I → ℝ) (i : I) : Prop :=
  dt / dx * (Rusanov.waveSpeed (u (g.prev i)) (u i) +
    Rusanov.waveSpeed (u i) (u (g.next i))) ≤ 1 / 3

private noncomputable def faceDissipation (a b : ℝ) : ℝ :=
  entropyPotential b - entropyPotential a - (b - a) * Rusanov.eval a b

private theorem faceDissipation_lower (a b : ℝ) :
    Rusanov.waveSpeed a b * (b - a)^2 / 3 ≤ faceDissipation a b := by
  let speed := Rusanov.waveSpeed a b
  have ha : -a ≤ speed := (neg_le_abs a).trans (le_max_left _ _)
  have hb : b ≤ speed := (le_abs_self b).trans (le_max_right _ _)
  have h : 0 ≤ 2 * speed - (b - a) := by linarith
  have ec := EntropyConservativeFlux.entropyConservative a b
  change (b - a) * EntropyConservativeFlux.eval a b = entropyPotential b - entropyPotential a at ec
  rw [faceDissipation, ← ec, Rusanov.eval_eq_entropyConservative_sub]
  change speed * (b - a)^2 / 3 ≤
    (b - a) * EntropyConservativeFlux.eval a b -
      (b - a) * (EntropyConservativeFlux.eval a b - (speed / 2 - (b - a) / 12) * (b - a))
  nlinarith only [mul_nonneg h (sq_nonneg (b - a))]

private theorem faceFlux_bounds (a b : ℝ) :
    |Rusanov.eval a b - physicalFlux a| ≤ Rusanov.waveSpeed a b * |b - a| ∧
    |Rusanov.eval a b - physicalFlux b| ≤ Rusanov.waveSpeed a b * |b - a| := by
  let speed := Rusanov.waveSpeed a b
  have meanBound := abs_le.mp (Rusanov.abs_mean_le_waveSpeed a b)
  change -speed ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ speed at meanBound
  have hLeft : |(a + b) / 4 - speed / 2| ≤ speed :=
    abs_le.mpr ⟨by linarith [meanBound.1], by linarith [meanBound.1, meanBound.2]⟩
  have hRight : |-(a + b) / 4 - speed / 2| ≤ speed :=
    abs_le.mpr ⟨by linarith [meanBound.2], by linarith [meanBound.1, meanBound.2]⟩
  have leftEq : Rusanov.eval a b - physicalFlux a =
      ((a + b) / 4 - speed / 2) * (b - a) := by
    simp only [Rusanov.eval, physicalFlux, speed]
    ring
  have rightEq : Rusanov.eval a b - physicalFlux b =
      (-(a + b) / 4 - speed / 2) * (b - a) := by
    simp only [Rusanov.eval, physicalFlux, speed]
    ring
  rw [leftEq, rightEq, abs_mul, abs_mul]
  exact ⟨mul_le_mul_of_nonneg_right hLeft (abs_nonneg _),
    mul_le_mul_of_nonneg_right hRight (abs_nonneg _)⟩

private theorem fluxJump_sq (a b c : ℝ) :
    (Rusanov.eval b c - Rusanov.eval a b)^2 ≤
      (Rusanov.waveSpeed a b + Rusanov.waveSpeed b c) *
        (Rusanov.waveSpeed a b * (b - a)^2 + Rusanov.waveSpeed b c * (c - b)^2) := by
  let p := Rusanov.waveSpeed a b
  let q := Rusanov.waveSpeed b c
  have hp : 0 ≤ p := (abs_nonneg a).trans (le_max_left _ _)
  have hq : 0 ≤ q := (abs_nonneg b).trans (le_max_left _ _)
  have bound : |Rusanov.eval b c - Rusanov.eval a b| ≤ p * |b - a| + q * |c - b| := by
    calc
      _ ≤ |Rusanov.eval b c - physicalFlux b| + |physicalFlux b - Rusanov.eval a b| :=
        abs_sub_le _ _ _
      _ ≤ q * |c - b| + p * |b - a| := by
        rw [abs_sub_comm (physicalFlux b)]
        exact add_le_add (faceFlux_bounds b c).1 (faceFlux_bounds a b).2
      _ = _ := add_comm _ _
  have boundSq := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs] at boundSq
  have weighted : (p * |b - a| + q * |c - b|)^2 ≤
      (p + q) * (p * |b - a|^2 + q * |c - b|^2) := by
    nlinarith only [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (|b - a| - |c - b|))]
  rw [sq_abs, sq_abs] at weighted
  exact boundSq.trans weighted

private theorem flux_defect_identity (g : Grid I) (u : I → ℝ) (i : I) :
    u i * -(Rusanov.eval (u i) (u (g.next i)) - Rusanov.eval (u (g.prev i)) (u i)) +
        (burgersEntropyFlux g u i - burgersEntropyFlux g u (g.prev i)) =
      -(faceDissipation (u (g.prev i)) (u i) + faceDissipation (u i) (u (g.next i))) / 2 := by
  have h := cell_entropy_identity g 1 entropyVariable entropyPotential Rusanov.numericalFlux u i
  simp only [rhs, interfaceFlux, entropyVariable, Rusanov.numericalFlux, div_one, g.next_prev] at h
  unfold burgersEntropyFlux Rusanov.numericalFlux
  rw [h]
  unfold faceDissipation
  ring

/-- Fully discrete, with the original B4 entropy transfer and the quadratic time remainder. -/
theorem burgersEntropyStep_cell (g : Grid I) (dx dt : ℝ) (u : I → ℝ) (i : I)
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hcfl : burgersEntropyCfl g dx dt u i) :
    quadraticEntropy (burgersEntropyStep g dx dt u i) - quadraticEntropy (u i) +
      (dt / dx) * (burgersEntropyFlux g u i - burgersEntropyFlux g u (g.prev i)) ≤ 0 := by
  let a := u (g.prev i)
  let b := u i
  let c := u (g.next i)
  let κ := dt / dx
  let dF := Rusanov.eval b c - Rusanov.eval a b
  let speed := Rusanov.waveSpeed a b + Rusanov.waveSpeed b c
  let W := Rusanov.waveSpeed a b * (b - a)^2 + Rusanov.waveSpeed b c * (c - b)^2
  have hκ : 0 ≤ κ := div_nonneg hdt hdx.le
  have hW : 0 ≤ W := by
    exact add_nonneg
      (mul_nonneg ((abs_nonneg a).trans (le_max_left _ _)) (sq_nonneg _))
      (mul_nonneg ((abs_nonneg b).trans (le_max_left _ _)) (sq_nonneg _))
  have hs : κ * speed ≤ 1 / 3 := hcfl
  have hFlux : dF ^ 2 ≤ speed * W := fluxJump_sq a b c
  have hTime : κ ^ 2 * dF ^ 2 ≤ κ * W / 3 := calc
    _ ≤ κ ^ 2 * (speed * W) := mul_le_mul_of_nonneg_left hFlux (sq_nonneg _)
    _ = (κ * W) * (κ * speed) := by ring
    _ ≤ (κ * W) * (1 / 3) := mul_le_mul_of_nonneg_left hs (mul_nonneg hκ hW)
    _ = _ := by ring
  have hD : W / 3 ≤ faceDissipation a b + faceDissipation b c := by
    dsimp [W]
    linarith [faceDissipation_lower a b, faceDissipation_lower b c]
  have hWeighted := mul_le_mul_of_nonneg_left hD hκ
  have hStep : burgersEntropyStep g dx dt u i = b - κ * dF := by
    simp only [burgersEntropyStep, Time.ForwardEuler.step, rhs, interfaceFlux,
      Rusanov.numericalFlux, g.next_prev, a, b, c, κ, dF]
    ring
  have hIdentity : b * -dF + (burgersEntropyFlux g u i - burgersEntropyFlux g u (g.prev i)) =
      -(faceDissipation a b + faceDissipation b c) / 2 := flux_defect_identity g u i
  rw [hStep]
  change quadraticEntropy (b - κ * dF) - quadraticEntropy b +
    κ * (burgersEntropyFlux g u i - burgersEntropyFlux g u (g.prev i)) ≤ 0
  calc
    _ = κ * (b * -dF + (burgersEntropyFlux g u i - burgersEntropyFlux g u (g.prev i))) +
        κ^2 * dF^2 / 2 := by unfold quadraticEntropy; ring
    _ ≤ 0 := by
      rw [hIdentity]
      linarith only [hTime, hWeighted]

/-- Summing a local entropy balance cancels each periodic entropy transfer. -/
theorem entropy_total_of_cell [Fintype I] (g' : Grid I) (dx' ratio : ℝ) (u v face : I → ℝ)
    (hdx : 0 ≤ dx')
    (cell : ∀ i, quadraticEntropy (v i) - quadraticEntropy (u i) + ratio * (face i - face (g'.prev i)) ≤ 0) :
    dx' * (∑ i, quadraticEntropy (v i)) ≤ dx' * (∑ i, quadraticEntropy (u i)) := by
  have bound := Finset.sum_le_sum (s := Finset.univ) fun i _ => cell i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, g'.sum_prev, sub_self, mul_zero, add_zero,
    Finset.sum_const_zero, sub_nonpos] at bound
  exact mul_le_mul_of_nonneg_left bound hdx

theorem burgersEntropyStep_total [Fintype I] (g : Grid I) (dx dt : ℝ) (u : I → ℝ)
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hcfl : ∀ i, burgersEntropyCfl g dx dt u i) :
    dx * (∑ i, quadraticEntropy (burgersEntropyStep g dx dt u i)) ≤
      dx * (∑ i, quadraticEntropy (u i)) :=
  entropy_total_of_cell g dx (dt / dx) u (burgersEntropyStep g dx dt u)
    (burgersEntropyFlux g u) hdx.le
    (fun i => burgersEntropyStep_cell g dx dt u i hdx hdt (hcfl i))

theorem burgersEntropyStep_mass [Fintype I] (g : Grid I) (dx dt : ℝ) (u : I → ℝ)
    (hdx : dx ≠ 0) :
    dx * (∑ i, burgersEntropyStep g dx dt u i) = dx * (∑ i, u i) := by
  unfold burgersEntropyStep
  rw [Time.ForwardEuler.step_sum dt (rhs g dx Rusanov.numericalFlux) u
    (rhs_sum_zero g dx hdx Rusanov.numericalFlux u)]

end CFDLean.Scalar.FiniteVolume
