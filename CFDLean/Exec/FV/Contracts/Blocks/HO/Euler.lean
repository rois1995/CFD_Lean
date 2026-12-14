import CFDLean.Exec.FV.Contracts.Euler
import CFDLean.Exec.FV.Contracts.Blocks.Instances.Euler2D
import CFDLean.Exec.FV.Contracts.Blocks.HO.Tableau

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open Euler1D

abbrev eulerLineDomain (γ : ℝ) : Set (Vector 3) := {u | (decode u).Admissible γ}

theorem eulerLine_strict_domain (γ : ℝ) (u : Vector 3) :
    u ∈ eulerLineDomain γ ↔ Instances.eulerAdmissible γ u := by
  change (decode u).Admissible γ ↔ 0 < u 0 ∧ 0 < FV1D.pressure 1 Scalar.two γ u
  simp [Conservative.Admissible, Conservative.pressure, decode,
    FV1D.pressure, squareSum, pow_two, show (Scalar.two : ℝ) = 2 from rfl]

private theorem eulerLine_flux_eq (γ a : ℝ) (u : Vector 3) :
    (eulerModel γ).flux a u = a • flux γ u := by
  funext k
  change a * (FV1D.euler 1 2 γ abs Real.sqrt max).flux u k = _
  fin_cases k <;> simp [FV1D.euler, FV1D.pressure, flux, decode, encode, physicalFlux,
    Conservative.pressure, squareSum, dot, pow_two, Matrix.cons_val_two]

private theorem eulerLine_speed_eq (γ a : ℝ) (l r : Vector 3) :
    (eulerModel γ).speed a l r = |a| * speed γ l r := by
  have eq := congrFun (congrFun (euler_unitSpeed γ) l) r
  change |(1 : ℝ)| * (FV1D.euler 1 2 γ abs Real.sqrt max).speed l r = _ at eq
  rw [abs_one, one_mul] at eq
  change |a| * (FV1D.euler 1 2 γ abs Real.sqrt max).speed l r = _
  rw [eq]

theorem eulerLine_modelContract (γ : ℝ) (hg : 1 < γ) :
    ModelContract (eulerModel γ) (eulerLineDomain γ) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, eulerDomain_convex γ hg, ?_⟩
  intro a b u
  simp only [eulerLine_flux_eq, add_smul]

private theorem eulerLine_split {γ a : ℝ} (hg : 1 < γ) (ha : a ≠ 0)
    {u : Vector 3} (hu : u ∈ eulerLineDomain γ) (unit : ℝ)
    (bound : endpointSpeed γ u ≤ unit) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    u + (s / (|a| * unit)) • (eulerModel γ).flux a u ∈ eulerLineDomain γ := by
  have hp := (endpointSpeed_pos hg hu).trans_le bound
  have habs : 0 < |a| := abs_pos.mpr ha
  have sign : a / |a| = 1 ∨ a / |a| = -1 := by
    rcases lt_or_gt_of_ne ha with neg | pos
    · right
      rw [abs_of_neg neg]
      field_simp
    · left
      rw [abs_of_pos pos, div_self ha]
  have sign' : s * (a / |a|) = 1 ∨ s * (a / |a|) = -1 := by
    rcases hs with rfl | rfl <;> rcases sign with h | h <;> rw [h] <;> norm_num
  have eq : s / (|a| * unit) * a = (s * (a / |a|)) / unit := by
    field_simp [habs.ne', hp.ne']
  rw [eulerLine_flux_eq, smul_smul, eq]
  apply splitState_admissible hg u hu unit _ bound
  rcases sign' with h | h
  · exact .inl (by rw [h])
  · exact .inr (by rw [h, neg_div])

/-- The area-generic periodic-line adapter keeps the accepted Euler one-sided split. -/
theorem eulerLine_fluxContract (γ : ℝ) (hg : 1 < γ) :
    FluxContract (eulerModel γ) (eulerLineDomain γ) (rusanov (eulerModel γ) (1/2))
      (fun a l r => (eulerModel γ).speed a l r / 2) (1/2) := by
  let model := eulerModel γ
  have form := rusanov_eq_real model (eulerLine_modelContract γ hg).ops
  have positive (a : ℝ) (l r : Vector 3) (ha : a ≠ 0) (hl : l ∈ eulerLineDomain γ) :
      0 < model.speed a l r := by
    rw [eulerLine_speed_eq]
    exact mul_pos (abs_pos.mpr ha) (faceSpeed_pos hg hl)
  have nonneg (a : ℝ) {l r : Vector 3} (hl : l ∈ eulerLineDomain γ) (_ : r ∈ eulerLineDomain γ) :
      0 ≤ model.speed a l r / 2 := by
    by_cases ha : a = 0
    · change 0 ≤ (eulerModel γ).speed a l r / 2
      simp [ha, eulerLine_speed_eq]
    · exact (div_pos (positive a l r ha hl) (by norm_num)).le
  refine ⟨nonneg, ?_, ?_⟩
  · intro a l r hl hr
    by_cases ha : a = 0
    · subst a
      refine ⟨0, ⟨le_rfl, nonneg 0 hl hr⟩, l, hl, ?_⟩
      rw [form]
      simp [model, eulerLine_flux_eq, eulerLine_speed_eq]
    · let c := model.speed a l r
      have cp : 0 < c := positive a l r ha hl
      refine ⟨c / 2, ⟨nonneg a hl hr, le_rfl⟩, r + (-1 / c) • model.flux a r, ?_, ?_⟩
      · change r + (-1 / model.speed a l r) • model.flux a r ∈ eulerLineDomain γ
        rw [eulerLine_speed_eq]
        exact eulerLine_split hg ha hr (speed γ l r) (le_max_right _ _) (-1) (.inr rfl)
      · rw [form]
        change (1/2 : ℝ) • (model.flux a l + model.flux a r) - (c * (1/2)) • (r - l) =
          (1/2 : ℝ) • model.flux a l + (c / 2) • (l - (r + (-1 / c) • model.flux a r))
        match_scalars <;> field_simp [cp.ne']
  · intro a l r hl hr
    by_cases ha : a = 0
    · subst a
      refine ⟨0, ⟨le_rfl, nonneg 0 hl hr⟩, r, hr, ?_⟩
      rw [form]
      simp [model, eulerLine_flux_eq, eulerLine_speed_eq]
    · let c := model.speed a l r
      have cp : 0 < c := positive a l r ha hl
      refine ⟨c / 2, ⟨nonneg a hl hr, le_rfl⟩, l + (1 / c) • model.flux a l, ?_, ?_⟩
      · change l + (1 / model.speed a l r) • model.flux a l ∈ eulerLineDomain γ
        rw [eulerLine_speed_eq]
        exact eulerLine_split hg ha hl (speed γ l r) (le_max_left _ _) 1 (.inl rfl)
      · rw [form]
        change (1/2 : ℝ) • (model.flux a l + model.flux a r) - (c * (1/2)) • (r - l) =
          (1/2 : ℝ) • model.flux a r - (c / 2) • (r - (l + (1 / c) • model.flux a l))
        match_scalars <;> field_simp [cp.ne']

end CFDLean.Exec.FV.Contracts.Blocks

end
