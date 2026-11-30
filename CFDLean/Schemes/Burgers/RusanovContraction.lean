import CFDLean.Schemes.Burgers.RusanovMuscl
import CFDLean.Time.L1Contraction

noncomputable section
namespace CFDLean.Burgers.Rusanov

open CFDLean.Periodic
open scoped BigOperators

/-- B1 and B3-K give order preservation under the sufficient shared-box CFL. -/
theorem eulerStep_monotoneOn {n : ℕ} (g : Grid (Fin n)) {dx dt A : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hcfl : 4 * A * dt ≤ dx) :
    MonotoneOn (eulerStep g dx dt) (Set.Icc (fun _ => -A) (fun _ => A)) := by
  intro u hu v hv huv i
  let l := g.prev i
  let r := g.next i
  let rate := dt / dx
  have hrate : 0 ≤ rate := div_nonneg hdt hdx.le
  have hC : rate * (4 * A) ≤ 1 := by
    dsimp [rate]
    rw [div_mul_eq_mul_div, div_le_one hdx]
    simpa [mul_comm] using hcfl
  have ab (w : Fin n → ℝ) (hw : w ∈ Set.Icc (fun _ => -A) (fun _ => A)) (j : Fin n) :
      |w j| ≤ A := abs_le.mpr ⟨hw.1 j, hw.2 j⟩
  have hr := eval_anti_right (u i) (u r) (v r) (huv r)
  have hl := eval_mono_left (u l) (v l) (u i) (huv l)
  have hright := eval_lipschitz_left A (v i) (u i) (v r) (ab v hv i) (ab u hu i) (ab v hv r)
  have hleft := eval_lipschitz_right A (v l) (u i) (v i) (ab v hv l) (ab u hu i) (ab v hv i)
  rw [abs_of_nonneg (sub_nonneg.mpr (huv i))] at hright
  rw [abs_of_nonpos (sub_nonpos.mpr (huv i))] at hleft
  have hchange : (eval (v i) (v r) - eval (v l) (v i)) -
      (eval (u i) (u r) - eval (u l) (u i)) ≤ (4 * A) * (v i - u i) := by
    linarith [le_abs_self (eval (v i) (v r) - eval (u i) (v r)),
      le_abs_self (eval (v l) (u i) - eval (v l) (v i))]
  have hscaled := mul_le_mul_of_nonneg_left hchange hrate
  have hcentre := mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr (huv i))
  change eulerStep g dx dt u i ≤ eulerStep g dx dt v i
  simp only [eulerStep, Time.ForwardEuler.step, Scalar.FiniteVolume.rhs,
    Scalar.FiniteVolume.interfaceFlux, Grid.next_prev, numericalFlux]
  change u i + dt * (-(eval (u i) (u r) - eval (u l) (u i)) / dx) ≤
    v i + dt * (-(eval (v i) (v r) - eval (v l) (v i)) / dx)
  calc
    _ = u i - rate * (eval (u i) (u r) - eval (u l) (u i)) := by dsimp [rate]; ring
    _ ≤ v i - rate * (eval (v i) (v r) - eval (v l) (v i)) := by
      rw [one_mul] at hcentre
      linarith [hscaled, hcentre, mul_assoc rate (4 * A) (v i - u i)]
    _ = _ := by dsimp [rate]; ring

/-- The conservative Rusanov update contracts the L¹ distance on the shared box. -/
theorem eulerStep_l1_contraction {n : ℕ} (g : Grid (Fin n)) {dx dt A : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hcfl : 4 * A * dt ≤ dx)
    {u v : Fin n → ℝ} (hu : u ∈ Set.Icc (fun _ => -A) (fun _ => A))
    (hv : v ∈ Set.Icc (fun _ => -A) (fun _ => A)) :
    Time.l1Distance (eulerStep g dx dt u) (eulerStep g dx dt v) ≤ Time.l1Distance u v :=
  Time.l1_contraction _ _ _ (eulerStep_monotoneOn g hdx hdt hcfl)
    (fun w _ => eulerStep_sum g dx dt hdx.ne' w) hu hv

/-- The E1P CFL retains the shared box in each exact Forward Euler stage. -/
theorem eulerStep_mem_sharedBox {n : ℕ} (g : Grid (Fin n)) {dx dt A : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hA : 0 ≤ A) (hcfl : 4 * A * dt ≤ dx)
    {u : Fin n → ℝ} (hu : u ∈ Set.Icc (fun _ => -A) (fun _ => A)) :
    eulerStep g dx dt u ∈ Set.Icc (fun _ => -A) (fun _ => A) := by
  have hcfl' : 2 * (dt * max |(-A)| |A|) ≤ dx := by
    simp only [abs_neg, abs_of_nonneg hA, max_self]
    nlinarith [mul_nonneg hA hdt]
  have h := eulerStep_mem g dx dt (-A) A hdx hdt hcfl' u (fun i => ⟨hu.1 i, hu.2 i⟩)
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

/-- The exact Shu–Osher step retains the shared box under the E1P CFL. -/
theorem ssprk3Step_mem_sharedBox {n : ℕ} (g : Grid (Fin n)) {dx dt A : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hA : 0 ≤ A) (hcfl : 4 * A * dt ≤ dx)
    {u : Fin n → ℝ} (hu : u ∈ Set.Icc (fun _ => -A) (fun _ => A)) :
    ssprk3Step g dx dt u ∈ Set.Icc (fun _ => -A) (fun _ => A) :=
  Time.SSP.ssprk3_mem _ _ (convex_Icc _ _)
    (fun _ => eulerStep_mem_sharedBox g hdx hdt hA hcfl) u hu

/-- Every intermediate stage in the exact Shu–Osher step also stays in the shared box. -/
theorem ssprk3Stages_mem_sharedBox {n : ℕ} (g : Grid (Fin n)) {dx dt A : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hA : 0 ≤ A) (hcfl : 4 * A * dt ≤ dx)
    {u : Fin n → ℝ} (hu : u ∈ Set.Icc (fun _ => -A) (fun _ => A)) :
    let H := eulerStep g dx dt
    let B : Set (Fin n → ℝ) := Set.Icc (fun _ => -A) (fun _ => A)
    let z := (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • H (H u)
    H u ∈ B ∧ H (H u) ∈ B ∧ z ∈ B ∧ H z ∈ B := by
  dsimp only
  have hy := eulerStep_mem_sharedBox g hdx hdt hA hcfl hu
  have hy' := eulerStep_mem_sharedBox g hdx hdt hA hcfl hy
  have hz := (convex_Icc _ _) hu hy' (a := (3 / 4 : ℝ)) (b := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hy, hy', hz, eulerStep_mem_sharedBox g hdx hdt hA hcfl hz⟩

/-- Positive affine weights transfer Euler order preservation to the Shu–Osher step. -/
theorem ssprk3Step_monotoneOn {n : ℕ} (g : Grid (Fin n)) {dx dt A : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hA : 0 ≤ A) (hcfl : 4 * A * dt ≤ dx) :
    MonotoneOn (ssprk3Step g dx dt) (Set.Icc (fun _ => -A) (fun _ => A)) := by
  let H := eulerStep g dx dt
  let B : Set (Fin n → ℝ) := Set.Icc (fun _ => -A) (fun _ => A)
  have hH : ∀ u ∈ B, H u ∈ B := fun _ => eulerStep_mem_sharedBox g hdx hdt hA hcfl
  have hm : MonotoneOn H B := eulerStep_monotoneOn g hdx hdt hcfl
  intro u hu v hv huv
  have h1 := hm hu hv huv
  have h2 := hm (hH _ hu) (hH _ hv) h1
  let Z (w : Fin n → ℝ) := (3 / 4 : ℝ) • w + (1 / 4 : ℝ) • H (H w)
  have hz (w : Fin n → ℝ) (hw : w ∈ B) : Z w ∈ B :=
    (convex_Icc _ _ : Convex ℝ B) hw (hH _ (hH _ hw)) (by norm_num) (by norm_num) (by norm_num)
  have hZ : Z u ≤ Z v := by
    intro i
    simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [huv i, h2 i]
  have h3 := hm (hz u hu) (hz v hv) hZ
  intro i
  change (1 / 3 : ℝ) * u i + (2 / 3 : ℝ) * H (Z u) i ≤
    (1 / 3 : ℝ) * v i + (2 / 3 : ℝ) * H (Z v) i
  linarith [huv i, h3 i]

/-- Order and the existing SSPRK3 conservation law give L¹ contraction on the shared box. -/
theorem ssprk3Step_l1_contraction {n : ℕ} (g : Grid (Fin n)) {dx dt A : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hA : 0 ≤ A) (hcfl : 4 * A * dt ≤ dx)
    {u v : Fin n → ℝ} (hu : u ∈ Set.Icc (fun _ => -A) (fun _ => A))
    (hv : v ∈ Set.Icc (fun _ => -A) (fun _ => A)) :
    Time.l1Distance (ssprk3Step g dx dt u) (ssprk3Step g dx dt v) ≤ Time.l1Distance u v :=
  Time.l1_contraction _ _ _ (ssprk3Step_monotoneOn g hdx hdt hA hcfl)
    (fun w _ => ssprk3Step_sum g dx dt hdx.ne' w) hu hv

end CFDLean.Burgers.Rusanov
