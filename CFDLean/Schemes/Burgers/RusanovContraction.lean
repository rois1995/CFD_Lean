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

end CFDLean.Burgers.Rusanov
