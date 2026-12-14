import CFDLean.Exec.FV.Instances.BurgersHLL
import CFDLean.Exec.FV.Contracts.Blocks.Extension.HLL

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks.HLLX

open Instances.BurgersHLL

private theorem negMax (a b : ℝ) : -max a b = min (-a) (-b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_right (neg_le_neg h)]
  · rw [max_eq_left h, min_eq_left (neg_le_neg h)]

private theorem negMin (a b : ℝ) : -min a b = max (-a) (-b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h)]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h)]

theorem signals_eq (normal left right : ℝ) :
    signals normal left right = (hllLeft normal left right, hllRight normal left right) := by
  change (-max (-0) (-(-max (-(normal * left)) (-(normal * right)))),
    max 0 (max (normal * left) (normal * right))) = _
  simp [hllLeft, hllRight, negMax]

theorem transfer_eq {A : Type} [AddCommGroup A] (p : A →+ ℝ) :
    transfer p = burgersHLL p := by
  funext area left right
  unfold transfer burgersHLL
  dsimp only
  rw [signals_eq]
  have h : hllLeft (p area) left right ≤ hllRight (p area) left right :=
    (min_le_left _ _).trans (le_max_left _ _)
  rcases h.lt_or_eq with h | h
  · simp [fromSignals, h, h.ne]
    rfl
  · simp [fromSignals, h]

theorem rate_eq {A : Type} [AddCommGroup A] (p : A →+ ℝ) :
    rate p = burgersHLLRate p := by
  funext area left right
  rw [rate, signals_eq]
  rfl

theorem line_refines :
    transfer (line (α := ℝ)) = burgersHLL lineBurgersProjection ∧
      rate (line (α := ℝ)) = burgersHLLRate lineBurgersProjection :=
  ⟨transfer_eq lineBurgersProjection, rate_eq lineBurgersProjection⟩

theorem diagonal_refines :
    transfer (diagonal (α := ℝ)) = burgersHLL diagonalBurgersProjection ∧
      rate (diagonal (α := ℝ)) = burgersHLLRate diagonalBurgersProjection :=
  ⟨transfer_eq diagonalBurgersProjection, rate_eq diagonalBurgersProjection⟩

theorem fromSignals_equal {α : Type} [Scalar α] [Preorder α] [DecidableLT α]
    (normal left right signal : α) :
    fromSignals normal left right (signal, signal) = 0 := by
  simp [fromSignals]

theorem rate_abs {A : Type} [AddCommGroup A] (p : A →+ ℝ) (area : A) (l r : ℝ) :
    rate p area l r = |p area| * max |l| |r| := by
  rw [rate_eq, burgersHLLRate]
  unfold hllLeft hllRight
  have extrema (x y : ℝ) :
      max (-min 0 (min x y)) (max 0 (max x y)) = max |x| |y| := by
    rw [negMin, neg_zero, negMin]
    calc
      _ = max (max 0 0) (max (max x (-x)) (max y (-y))) := by ac_rfl
      _ = max |x| |y| := by
        rw [max_self, ← abs_eq_max_neg, ← abs_eq_max_neg,
          max_eq_right ((abs_nonneg x).trans (le_max_left _ _))]
  rw [extrema, abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg _)]

theorem consistent {A : Type} [AddCommGroup A] (p : A →+ ℝ) (area : A) (u : ℝ) :
    transfer p area u u = p area * Scalar.burgersFlux u := by
  unfold transfer
  dsimp only
  rw [signals_eq]
  simp only [hllLeft, hllRight, min_self, max_self, fromSignals]
  split
  · rename_i h
    field_simp [sub_ne_zero.mpr h.ne']
    ring
  · rename_i h
    have hu : p area * u = 0 := by
      have low := min_le_right (0 : ℝ) (p area * u)
      have high := le_max_right (0 : ℝ) (p area * u)
      have lzero := min_le_left (0 : ℝ) (p area * u)
      have rzero := le_max_left (0 : ℝ) (p area * u)
      have eq := le_antisymm (lzero.trans rzero) (le_of_not_gt h)
      linarith
    change 0 = p area * (u * u / 2)
    rw [← mul_div_assoc, ← mul_assoc, hu, zero_mul, zero_div]

theorem reversed {A : Type} [AddCommGroup A] (p : A →+ ℝ) (area : A) (l r : ℝ) :
    transfer p (-area) r l = -transfer p area l r := by
  have left (a x y : ℝ) : hllLeft (-a) y x = -hllRight a x y := by
    simp only [hllLeft, hllRight, negMax, neg_zero, neg_mul]
    rw [min_comm (-(a * y)) (-(a * x))]
  have right (a x y : ℝ) : hllRight (-a) y x = -hllLeft a x y := by
    simp only [hllLeft, hllRight, negMin, neg_zero, neg_mul]
    rw [max_comm (-(a * y)) (-(a * x))]
  simp only [transfer, map_neg, signals_eq, left, right, fromSignals, neg_lt_neg_iff]
  split
  · rw [show -hllLeft (p area) l r - -hllRight (p area) l r =
        hllRight (p area) l r - hllLeft (p area) l r by ring, ← neg_div]
    congr 1
    ring
  · simp

theorem zero_rate_of_coincident {A : Type} [AddCommGroup A] (p : A →+ ℝ) (area : A)
    (l r : ℝ) (h : hllLeft (p area) l r = hllRight (p area) l r) :
    transfer p area l r = 0 ∧ rate p area l r = 0 := by
  rw [transfer_eq, rate_eq]
  have low : hllLeft (p area) l r ≤ 0 := min_le_left _ _
  have high : 0 ≤ hllRight (p area) l r := le_max_left _ _
  have hz : hllRight (p area) l r = 0 := le_antisymm (h ▸ low) high
  simp [burgersHLL, burgersHLLRate, h, hz]

end CFDLean.Exec.FV.Contracts.Blocks.HLLX
