import CFDLean.Schemes.Burgers.RusanovContraction

namespace CFDLean.Burgers.Rusanov

open CFDLean.Periodic CFDLean.Time
open scoped BigOperators

noncomputable section

def viscosity (x z : ℝ) : ℝ := waveSpeed x z * (x - z)

/-- The one-sided slope of the dissipation in the center slot. -/
def CenterSlope (lo hi left right bound : ℝ) : Prop :=
  ∀ x y z, x ∈ Set.Icc lo hi → y ∈ Set.Icc lo hi → z ∈ Set.Icc left right →
    x ≤ y → viscosity y z - viscosity x z ≤ bound * (y - x)

theorem centerSlope_of_bounds {lo hi left right speed jump : ℝ} (hj : 0 ≤ jump)
    (hs : ∀ x ∈ Set.Icc lo hi, ∀ z ∈ Set.Icc left right, waveSpeed x z ≤ speed)
    (hb : ∀ z ∈ Set.Icc left right,
      (∀ x ∈ Set.Icc lo hi, |x| ≤ |z|) ∨
      ((∀ x ∈ Set.Icc lo hi, 0 ≤ x → x - z ≤ jump) ∧
       (∀ x ∈ Set.Icc lo hi, x ≤ 0 → z - x ≤ jump))) :
    CenterSlope lo hi left right (speed + jump) := by
  intro x y z hx hy hz hxy
  have hsY := hs y hy z hz
  rcases hb z hz with inactive | ⟨pos, neg⟩
  · have h₁ := inactive x hx
    have h₂ := inactive y hy
    simp only [viscosity, waveSpeed, max_eq_right h₁, max_eq_right h₂]
    have := mul_le_mul_of_nonneg_right (show |z| ≤ speed + jump by
      simpa [waveSpeed, max_eq_right h₂] using hsY.trans (le_add_of_nonneg_right hj))
      (sub_nonneg.mpr hxy)
    linarith only [this]
  · have sameSign (a b : ℝ) (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi)
        (hab : a ≤ b) (sign : 0 ≤ a ∨ b ≤ 0) :
        viscosity b z - viscosity a z ≤ (speed + jump) * (b - a) := by
      have hΔ : 0 ≤ b - a := sub_nonneg.mpr hab
      have main := mul_le_mul_of_nonneg_right (hs b hb z hz) hΔ
      have extra : (waveSpeed b z - waveSpeed a z) * (a-z) ≤ jump * (b-a) := by
        rcases sign with ha₀ | hb₀
        · have hb₀ := ha₀.trans hab
          have order : max a |z| ≤ max b |z| := max_le_max hab le_rfl
          have gap : max b |z| ≤ max a |z| + (b-a) :=
            max_le (by linarith [le_max_left a |z|]) (by linarith [le_max_right a |z|])
          simp only [waveSpeed, abs_of_nonneg ha₀, abs_of_nonneg hb₀]
          calc
            _ ≤ (max b |z| - max a |z|) * jump :=
              mul_le_mul_of_nonneg_left (pos a ha ha₀) (sub_nonneg.mpr order)
            _ ≤ _ := mul_le_mul_of_nonneg_right (show max b |z| - max a |z| ≤ b-a by linarith only [gap]) hj
        · have ha₀ := hab.trans hb₀
          have order : max (-b) |z| ≤ max (-a) |z| := max_le_max (neg_le_neg hab) le_rfl
          have gap : max (-a) |z| ≤ max (-b) |z| + (b-a) :=
            max_le (by linarith [le_max_left (-b) |z|]) (by linarith [le_max_right (-b) |z|])
          simp only [waveSpeed, abs_of_nonpos ha₀, abs_of_nonpos hb₀]
          calc
            _ = (max (-a) |z| - max (-b) |z|) * (z-a) := by ring
            _ ≤ (max (-a) |z| - max (-b) |z|) * jump :=
              mul_le_mul_of_nonneg_left (neg a ha ha₀) (sub_nonneg.mpr order)
            _ ≤ _ := mul_le_mul_of_nonneg_right (show max (-a) |z| - max (-b) |z| ≤ b-a by linarith only [gap]) hj
      unfold viscosity
      linarith only [main, extra]
    by_cases hpos : 0 ≤ x
    · exact sameSign x y hx hy hxy (Or.inl hpos)
    by_cases hneg : y ≤ 0
    · exact sameSign x y hx hy hxy (Or.inr hneg)
    have h₁ := le_of_lt (lt_of_not_ge hpos)
    have h₂ := le_of_lt (lt_of_not_ge hneg)
    have hz₀ : (0 : ℝ) ∈ Set.Icc lo hi := ⟨hx.1.trans h₁, h₂.trans hy.2⟩
    linarith only [sameSign x 0 hx hz₀ h₁ (Or.inr le_rfl),
      sameSign 0 y hz₀ hy h₂ (Or.inl le_rfl)]

theorem guarded_euler_monotone {n : ℕ} (g : Grid (Fin n)) {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (lo hi left right : Fin n → ℝ)
    (hl : ∀ i, CenterSlope (lo i) (hi i) (lo (g.prev i)) (hi (g.prev i)) (left i))
    (hr : ∀ i, CenterSlope (lo i) (hi i) (lo (g.next i)) (hi (g.next i)) (right i))
    (guard : ∀ i, (dt/dx) * (left i + right i) ≤ 2) :
    MonotoneOn (eulerStep g dx dt) (Set.Icc lo hi) := by
  intro u hu v hv huv i
  have rate := div_nonneg hdt hdx.le
  have inc : 0 ≤ v i - u i := sub_nonneg.mpr (huv i)
  have lh := hl i (u i) (v i) (v (g.prev i)) ⟨hu.1 i, hu.2 i⟩
    ⟨hv.1 i, hv.2 i⟩ ⟨hv.1 _, hv.2 _⟩ (huv i)
  have rh := hr i (u i) (v i) (v (g.next i)) ⟨hu.1 i, hu.2 i⟩
    ⟨hv.1 i, hv.2 i⟩ ⟨hv.1 _, hv.2 _⟩ (huv i)
  have flux (a b c : ℝ) :
      eval b c - eval a b = ((c*c-a*a)/2 + viscosity b c + viscosity b a)/2 := by
    unfold eval viscosity waveSpeed physicalFlux
    rw [max_comm |a| |b|]
    ring
  have changeBound :
      (eval (v i) (v (g.next i)) - eval (v (g.prev i)) (v i)) -
      (eval (u i) (v (g.next i)) - eval (v (g.prev i)) (u i)) ≤
      (left i + right i) * (v i - u i) / 2 := by
    rw [flux, flux]
    linarith only [lh, rh]
  have nbr₁ := eval_anti_right (u i) (u (g.next i)) (v (g.next i)) (huv _)
  have nbr₂ := eval_mono_left (u (g.prev i)) (v (g.prev i)) (u i) (huv _)
  have total :
      (eval (v i) (v (g.next i)) - eval (v (g.prev i)) (v i)) -
      (eval (u i) (u (g.next i)) - eval (u (g.prev i)) (u i)) ≤
      (left i + right i) * (v i - u i) / 2 := by
    linarith only [changeBound, nbr₁, nbr₂]
  have hscaled := mul_le_mul_of_nonneg_left total rate
  have hc := mul_le_mul_of_nonneg_right (guard i) inc
  change eulerStep g dx dt u i ≤ eulerStep g dx dt v i
  simp only [eulerStep, Time.ForwardEuler.step, Scalar.FiniteVolume.rhs,
    Scalar.FiniteVolume.interfaceFlux, Grid.next_prev, numericalFlux]
  change u i + dt * (-(eval (u i) (u (g.next i)) - eval (u (g.prev i)) (u i)) / dx) ≤
    v i + dt * (-(eval (v i) (v (g.next i)) - eval (v (g.prev i)) (v i)) / dx)
  simp only [show ∀ f : ℝ, dt * (-f / dx) = -(dt/dx)*f from fun f => by ring]
  linarith only [hscaled, hc]

theorem product_l1_contraction {n : ℕ} (H : (Fin n → ℝ) → Fin n → ℝ)
    (lo hi : Fin n → ℝ) (ordered : MonotoneOn H (Set.Icc lo hi))
    (conservative : ∀ u ∈ Set.Icc lo hi, ∑ i, H u i = ∑ i, u i)
    {u v : Fin n → ℝ} (hu : u ∈ Set.Icc lo hi) (hv : v ∈ Set.Icc lo hi) :
    l1Distance (H u) (H v) ≤ l1Distance u v := by
  have hm : u ⊓ v ∈ Set.Icc lo hi := ⟨le_inf hu.1 hv.1, inf_le_left.trans hu.2⟩
  have hM : u ⊔ v ∈ Set.Icc lo hi := ⟨hu.1.trans le_sup_left, sup_le hu.2 hv.2⟩
  calc
    l1Distance (H u) (H v) ≤ ∑ i, (H (u ⊔ v) i - H (u ⊓ v) i) := by
      apply Finset.sum_le_sum
      intro i _
      have hlu := ordered hm hu inf_le_left i
      have hlv := ordered hm hv inf_le_right i
      have huu := ordered hu hM le_sup_left i
      have huv := ordered hv hM le_sup_right i
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = l1Distance u v := by
      rw [Finset.sum_sub_distrib, conservative _ hM, conservative _ hm,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change max (u i) (v i) - min (u i) (v i) = |u i - v i|
      rcases le_total (u i) (v i) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        exact (neg_sub (u i) (v i)).symm
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

end

end CFDLean.Burgers.Rusanov
