import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

noncomputable section
namespace CFDLean.Time

open scoped BigOperators

/-- Unweighted L¹ distance on a finite state space. -/
def l1Distance {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i, |u i - v i|

/-- The finite-box Crandall–Tartar argument. -/
theorem l1_contraction {n : ℕ} (H : (Fin n → ℝ) → Fin n → ℝ) (lo hi : ℝ)
    (ordered : MonotoneOn H (Set.Icc (fun _ => lo) (fun _ => hi)))
    (conservative : ∀ u ∈ Set.Icc (fun _ => lo) (fun _ => hi), ∑ i, H u i = ∑ i, u i)
    {u v : Fin n → ℝ} (hu : u ∈ Set.Icc (fun _ => lo) (fun _ => hi))
    (hv : v ∈ Set.Icc (fun _ => lo) (fun _ => hi)) :
    l1Distance (H u) (H v) ≤ l1Distance u v := by
  have hm : u ⊓ v ∈ Set.Icc (fun _ => lo) (fun _ => hi) :=
    ⟨le_inf hu.1 hv.1, inf_le_left.trans hu.2⟩
  have hM : u ⊔ v ∈ Set.Icc (fun _ => lo) (fun _ => hi) :=
    ⟨hu.1.trans le_sup_left, sup_le hu.2 hv.2⟩
  unfold l1Distance
  calc
    _ ≤ ∑ i, (H (u ⊔ v) i - H (u ⊓ v) i) := by
      apply Finset.sum_le_sum
      intro i _
      have hlu := ordered hm hu inf_le_left i
      have hlv := ordered hm hv inf_le_right i
      have huu := ordered hu hM le_sup_left i
      have huv := ordered hv hM le_sup_right i
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = ∑ i, ((u ⊔ v) i - (u ⊓ v) i) := by
      rw [Finset.sum_sub_distrib, conservative _ hm, conservative _ hM, Finset.sum_sub_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change max (u i) (v i) - min (u i) (v i) = |u i - v i|
      rcases le_total (u i) (v i) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        rw [neg_sub]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

end CFDLean.Time
