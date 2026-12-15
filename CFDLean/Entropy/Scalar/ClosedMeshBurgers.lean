import CFDLean.Entropy.Scalar.ClosedMesh
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A four-incidence Rusanov entropy bound, using positive face measures and metric closure. -/

noncomputable section

namespace CFDLean.Scalar.FiniteVolume.ClosedMesh

open CFDLean.Burgers
open scoped BigOperators

variable {C F B : Type*} [Fintype F] [Fintype B] [IsEmpty B] [DecidableEq C]

private def faceDissipation (a b : ℝ) : ℝ :=
  entropyPotential b - entropyPotential a - (b - a) * Rusanov.eval a b

private theorem faceDissipation_lower (a b : ℝ) :
    Rusanov.waveSpeed a b * (b - a)^2 / 3 ≤ faceDissipation a b := by
  have exactDefect : faceDissipation a b =
      (Rusanov.waveSpeed a b / 2 - (b - a) / 12) * (b - a)^2 := by
    have ec := EntropyConservativeFlux.entropyConservative a b
    change (b - a) * EntropyConservativeFlux.eval a b = entropyPotential b - entropyPotential a at ec
    rw [faceDissipation, ← ec, Rusanov.eval_eq_entropyConservative_sub]
    ring
  have jump : b - a ≤ 2 * Rusanov.waveSpeed a b := by
    have left := (neg_le_abs a).trans (le_max_left (|a|) (|b|))
    have right := (le_abs_self b).trans (le_max_right (|a|) (|b|))
    change -a ≤ Rusanov.waveSpeed a b at left
    change b ≤ Rusanov.waveSpeed a b at right
    linarith
  rw [exactDefect]
  calc
    _ = (Rusanov.waveSpeed a b / 3) * (b - a)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

private theorem rusanovEndpointBounds (a b : ℝ) :
    (Rusanov.eval a b - CFDLean.Burgers.physicalFlux a)^2 ≤ Rusanov.waveSpeed a b ^ 2 * (b - a)^2 ∧
    (CFDLean.Burgers.physicalFlux b - Rusanov.eval a b)^2 ≤ Rusanov.waveSpeed a b ^ 2 * (b - a)^2 := by
  let speed := Rusanov.waveSpeed a b
  have meanBound := abs_le.mp (Rusanov.abs_mean_le_waveSpeed a b)
  change -speed ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ speed at meanBound
  have left : |(a + b) / 4 - speed / 2| ≤ speed :=
    abs_le.mpr ⟨by linarith [meanBound.1], by linarith [meanBound.1, meanBound.2]⟩
  have right : |(a + b) / 4 + speed / 2| ≤ speed :=
    abs_le.mpr ⟨by linarith [meanBound.1, meanBound.2], by linarith [meanBound.2]⟩
  have leftFactor : Rusanov.eval a b - CFDLean.Burgers.physicalFlux a =
      ((a + b) / 4 - speed / 2) * (b - a) := by
    simp only [Rusanov.eval, CFDLean.Burgers.physicalFlux, speed]
    ring
  have rightFactor : CFDLean.Burgers.physicalFlux b - Rusanov.eval a b =
      ((a + b) / 4 + speed / 2) * (b - a) := by
    simp only [Rusanov.eval, CFDLean.Burgers.physicalFlux, speed]
    ring
  rw [leftFactor, rightFactor, mul_pow, mul_pow]
  refine ⟨mul_le_mul_of_nonneg_right ?_ (sq_nonneg _), mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)⟩
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) left 2
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) right 2

variable (m : Assembly.Interfaces C F B)

/-- The nonnegative face length counted at an incident cell, once per face. -/
def incidentLength (length : F → ℝ) (c : C) (f : F) : ℝ :=
  if m.tail f = c ∨ m.head f = c then length f else 0

private def delta (u : C → ℝ) (c : C) (f : F) : ℝ :=
  let a := u (m.tail f)
  let b := u (m.head f)
  if m.tail f = c then Rusanov.eval a b - CFDLean.Burgers.physicalFlux a
  else if m.head f = c then CFDLean.Burgers.physicalFlux b - Rusanov.eval a b
  else 0

/-- The usual Rusanov flux in the positive axis direction integrated over a face. -/
def burgersTransfer (length : F → ℝ) (u : C → ℝ) (f : F) : ℝ :=
  length f * Rusanov.eval (u (m.tail f)) (u (m.head f))

/-- The original two-point B4 entropy transfer, in the same orientation as the state transfer. -/
def burgersEntropyTransfer (length : F → ℝ) (u : C → ℝ) (f : F) : ℝ :=
  let a := u (m.tail f)
  let b := u (m.head f)
  length f * ((a + b) / 2 * Rusanov.eval a b - (entropyPotential a + entropyPotential b) / 2)

/-- Sum of the incident face lengths times speeds, scaled by the cell's timestep and volume. -/
def burgersCourant (length : F → ℝ) (volume : C → ℝ) (dt : ℝ) (u : C → ℝ) (c : C) : ℝ :=
  dt / volume c * ∑ f, incidentLength m length c f *
    Rusanov.waveSpeed (u (m.tail f)) (u (m.head f))

private theorem divergence_transfer (length : F → ℝ) (u : C → ℝ) (c : C)
    (closed : divergence m length c = 0) :
    divergence m (burgersTransfer m length u) c = ∑ f, length f * delta m u c f := by
  have oneFace (f : F) : FixedMesh.interior m f (burgersTransfer m length u f) c =
      length f * delta m u c f + CFDLean.Burgers.physicalFlux (u c) * FixedMesh.interior m f (length f) c := by
    by_cases tail : m.tail f = c
    · have head : m.head f ≠ c := fun eq => (m.distinct f) (tail.trans eq.symm)
      simp [FixedMesh.interior, burgersTransfer, delta, tail, head]
      ring
    · by_cases head : m.head f = c
      · simp [FixedMesh.interior, burgersTransfer, delta, tail, head]
        ring
      · simp [FixedMesh.interior, delta, tail, head]
  simp only [divergence, FixedMesh.residual, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at closed ⊢
  simp only [oneFace, Finset.sum_add_distrib, ← Finset.mul_sum, closed, mul_zero, add_zero]

private theorem entropy_defect (length : F → ℝ) (u : C → ℝ) (c : C)
    (closed : divergence m length c = 0) :
    -(u c * divergence m (burgersTransfer m length u) c) +
      divergence m (burgersEntropyTransfer m length u) c =
    -(∑ f, incidentLength m length c f * faceDissipation (u (m.tail f)) (u (m.head f))) / 2 := by
  have oneFace (f : F) : -(u c * (length f * delta m u c f)) +
        FixedMesh.interior m f (burgersEntropyTransfer m length u f) c =
      (u c * CFDLean.Burgers.physicalFlux (u c) - entropyPotential (u c)) * FixedMesh.interior m f (length f) c -
        incidentLength m length c f * faceDissipation (u (m.tail f)) (u (m.head f)) / 2 := by
    by_cases tail : m.tail f = c
    · have head : m.head f ≠ c := fun eq => (m.distinct f) (tail.trans eq.symm)
      simp [FixedMesh.interior, burgersEntropyTransfer, delta, incidentLength, faceDissipation, tail, head]
      ring
    · by_cases head : m.head f = c
      · simp [FixedMesh.interior, burgersEntropyTransfer, delta, incidentLength, faceDissipation, tail, head]
        ring
      · simp [FixedMesh.interior, delta, incidentLength, tail, head]
  rw [divergence_transfer m length u c closed]
  simp only [divergence, FixedMesh.residual, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at closed ⊢
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  simp only [oneFace, Finset.sum_sub_distrib, ← Finset.mul_sum, closed, mul_zero, zero_sub,
    ← Finset.sum_div, neg_div]

private theorem squaredResidual (length : F → ℝ) (u : C → ℝ) (c : C)
    (positive : ∀ f, 0 ≤ length f) (closed : divergence m length c = 0) :
    let speed f := incidentLength m length c f * Rusanov.waveSpeed (u (m.tail f)) (u (m.head f))
    let jump f := u (m.head f) - u (m.tail f)
    divergence m (burgersTransfer m length u) c ^ 2 ≤ (∑ f, speed f) * ∑ f, speed f * (jump f)^2 := by
  dsimp only
  rw [divergence_transfer m length u c closed]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ ?_ ?_ ?_
  · intro f _
    exact mul_nonneg (by unfold incidentLength; split <;> simp [positive])
      ((abs_nonneg _).trans (le_max_left _ _))
  · intro f _
    exact mul_nonneg (mul_nonneg (by unfold incidentLength; split <;> simp [positive])
      ((abs_nonneg _).trans (le_max_left _ _))) (sq_nonneg _)
  · intro f _
    let a := u (m.tail f)
    let b := u (m.head f)
    have bounds := rusanovEndpointBounds a b
    by_cases tail : m.tail f = c
    · change (length f * delta m u c f)^2 ≤
        (incidentLength m length c f * Rusanov.waveSpeed a b) *
          ((incidentLength m length c f * Rusanov.waveSpeed a b) * (b-a)^2)
      rw [show delta m u c f = Rusanov.eval a b - CFDLean.Burgers.physicalFlux a by simp only [delta, ite_eq_left tail, a, b],
        show incidentLength m length c f = length f by simp [incidentLength, tail], mul_pow]
      calc
        _ ≤ length f ^ 2 * (Rusanov.waveSpeed a b ^ 2 * (b-a)^2) :=
          mul_le_mul_of_nonneg_left bounds.1 (sq_nonneg _)
        _ = _ := by ring
    · by_cases head : m.head f = c
      · change (length f * delta m u c f)^2 ≤
          (incidentLength m length c f * Rusanov.waveSpeed a b) *
            ((incidentLength m length c f * Rusanov.waveSpeed a b) * (b-a)^2)
        rw [show delta m u c f = CFDLean.Burgers.physicalFlux b - Rusanov.eval a b by simp only [delta, ite_eq_right tail, ite_eq_left head, a, b],
          show incidentLength m length c f = length f by simp [incidentLength, head], mul_pow]
        calc
          _ ≤ length f ^ 2 * (Rusanov.waveSpeed a b ^ 2 * (b-a)^2) :=
            mul_le_mul_of_nonneg_left bounds.2 (sq_nonneg _)
          _ = _ := by ring
      · simp [delta, incidentLength, tail, head]

/-- Local exact quadratic-entropy inequality for the first-order Rusanov Cartesian candidate. -/
theorem burgers_cell_entropy (length : F → ℝ) (volume : C → ℝ) (dt : ℝ) (u : C → ℝ) (c : C)
    (positive : ∀ f, 0 ≤ length f) (hvol : 0 < volume c) (hdt : 0 ≤ dt)
    (closed : divergence m length c = 0) (cfl : burgersCourant m length volume dt u c ≤ 1 / 3) :
    quadraticEntropy (candidate m volume dt u (burgersTransfer m length u) c) - quadraticEntropy (u c) +
       dt / volume c * divergence m (burgersEntropyTransfer m length u) c ≤ 0 := by
  let k := dt / volume c
  let speed f := incidentLength m length c f * Rusanov.waveSpeed (u (m.tail f)) (u (m.head f))
  let jump f := u (m.head f) - u (m.tail f)
  let W := ∑ f, speed f * (jump f)^2
  let D := ∑ f, incidentLength m length c f * faceDissipation (u (m.tail f)) (u (m.head f))
  let G := divergence m (burgersTransfer m length u) c
  let Q := divergence m (burgersEntropyTransfer m length u) c
  have hk : 0 ≤ k := div_nonneg hdt hvol.le
  have hs : k * (∑ f, speed f) ≤ 1 / 3 := cfl
  have weight (f : F) : 0 ≤ incidentLength m length c f := by unfold incidentLength; split <;> simp [positive]
  have hW : 0 ≤ W := Finset.sum_nonneg fun f _ =>
    mul_nonneg (mul_nonneg (weight f) ((abs_nonneg _).trans (le_max_left _ _))) (sq_nonneg _)
  have hD : W / 3 ≤ D := by
    unfold W D
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun f _ => by
      simpa only [speed, jump, mul_div_assoc, mul_assoc] using
        mul_le_mul_of_nonneg_left (faceDissipation_lower (u (m.tail f)) (u (m.head f))) (weight f)
  have hFlux : G^2 ≤ (∑ f, speed f) * W := squaredResidual m length u c positive closed
  have hTime : k^2 * G^2 ≤ k * D := calc
    _ ≤ k^2 * ((∑ f, speed f) * W) := mul_le_mul_of_nonneg_left hFlux (sq_nonneg _)
    _ = (k * W) * (k * ∑ f, speed f) := by ring
    _ ≤ (k * W) * (1 / 3) := mul_le_mul_of_nonneg_left hs (mul_nonneg hk hW)
    _ = k * (W / 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hk
  have defect : -(u c * G) + Q = -D / 2 := entropy_defect m length u c closed
  change quadraticEntropy (u c - k * G) - quadraticEntropy (u c) + k * Q ≤ 0
  calc
    _ = k * (-(u c * G) + Q) + k^2 * G^2 / 2 := by unfold quadraticEntropy; ring
    _ ≤ 0 := by rw [defect]; linarith only [hTime]

variable [Fintype C]

/-- Summing the local inequalities cancels the shared periodic entropy transfers. -/
theorem burgers_total_entropy (length : F → ℝ) (volume : C → ℝ) (dt : ℝ) (u : C → ℝ)
    (positive : ∀ f, 0 ≤ length f) (hvol : ∀ c, 0 < volume c) (hdt : 0 ≤ dt)
    (closed : ∀ c, divergence m length c = 0)
    (cfl : ∀ c, burgersCourant m length volume dt u c ≤ 1 / 3) :
    entropy volume (candidate m volume dt u (burgersTransfer m length u)) ≤ entropy volume u := by
  let v := candidate m volume dt u (burgersTransfer m length u)
  let Q := divergence m (burgersEntropyTransfer m length u)
  have rows : ∀ c, volume c * quadraticEntropy (v c) - volume c * quadraticEntropy (u c) + dt * Q c ≤ 0 := by
    intro c
    have bound := mul_le_mul_of_nonneg_left (burgers_cell_entropy m length volume dt u c
      positive (hvol c) hdt (closed c) (cfl c)) (hvol c).le
    have time : volume c * (dt / volume c) = dt := by field_simp [(hvol c).ne']
    simpa only [v, Q, mul_add, mul_sub, ← mul_assoc, time, mul_zero] using bound
  have sum := Finset.sum_nonpos (fun c _ => rows c) (s := Finset.univ)
  have cancel : ∑ c, Q c = 0 := FixedMesh.closed_balance m _ _
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cancel, mul_zero,
    add_zero, sub_nonpos, entropy, v] at sum ⊢
  exact sum

end CFDLean.Scalar.FiniteVolume.ClosedMesh
