import CFDLean.Exec.FV.Contracts.PeriodicBindings
import CFDLean.Exec.FV.Instances.Burgers
import CFDLean.Exec.FV.SpatialCompatibility

noncomputable section
namespace CFDLean.Exec.FV.Contracts

open CFDLean.Burgers

private abbrev model := Instances.burgers (α := ℝ)
private theorem ops : RealStateOps model := ⟨rfl, rfl, rfl, rfl⟩

private theorem unitFlux : model.flux 1 = Burgers.physicalFlux := by
  funext u
  change 1 * (u*u/2) = u^2/2
  ring

private theorem unitSpeed : model.speed 1 = Rusanov.waveSpeed := by
  funext l r
  change |(1 : ℝ)| * max |l| |r| = max |l| |r|
  rw [abs_one, one_mul]

private theorem zeroFlux (L R : ℝ) (h : model.speed 1 L R = 0) : model.flux 1 L = model.flux 1 R := by
  rw [unitSpeed] at h
  have hl := le_max_left |L| |R|
  have hr := le_max_right |L| |R|
  change max |L| |R| = 0 at h
  rw [h] at hl hr
  rw [abs_nonpos_iff.mp hl, abs_nonpos_iff.mp hr]

/-- Burgers' secant velocity is bounded by the endpoint wave speed, so the bar lies in the same interval. -/
theorem burgers_bar_mem {m M L R : ℝ} (hL : L ∈ Set.Icc m M) (hR : R ∈ Set.Icc m M)
    (hp : 0 < (Instances.burgers (α := ℝ)).speed 1 L R) : barState Instances.burgers 1 L R ∈ Set.Icc m M := by
  rw [unitSpeed] at hp
  let a := Rusanov.waveSpeed L R
  let q := (L+R)/2
  have bound : -a ≤ q ∧ q ≤ a := abs_le.mp (Rusanov.abs_mean_le_waveSpeed L R)
  have ha : 0 < a := hp
  let wl := (a+q)/(2*a)
  let wr := (a-q)/(2*a)
  have hl : 0 ≤ wl := div_nonneg (by linarith [bound.1]) (by positivity)
  have hr : 0 ≤ wr := div_nonneg (sub_nonneg.mpr bound.2) (by positivity)
  have total : wl+wr=1 := by dsimp [wl, wr]; field_simp [ha.ne']; ring
  have mix := convex_Icc (𝕜 := ℝ) m M hL hR hl hr total
  have eq : barState model 1 L R = wl • L + wr • R := by
    simp only [barState, unitSpeed, ite_eq_right hp.ne', unitFlux, smul_eq_mul, Burgers.physicalFlux]
    change _ = (a+q)/(2*a)*L + (a-q)/(2*a)*R
    change (1/2 : ℝ)*(L+R) - 1/(2*a)*(R^2/2-L^2/2) = _
    dsimp only [q]
    field_simp [ha.ne']
    ring
  rwa [eq]

abbrev burgersStep {n : ℕ} (dx dt : ℝ) (u : Fin n → ℝ) : Fin n → ℝ :=
  uniformStep Instances.burgers (scalarComponents ℝ) dx dt u

theorem burgers_bounds {n : ℕ} (dx dt : ℝ) (hdx : 0 < dx) (hdt : 0 ≤ dt) (u : Fin n → ℝ) (m M : ℝ)
    (hcfl : ∀ i, 2 * (dt * Rusanov.waveSpeed (u i) (u (nextIdx i))) ≤ dx)
    (hm : ∀ i, m ≤ u i) (hM : ∀ i, u i ≤ M) (c : Fin n) : burgersStep dx dt u c ∈ Set.Icc m M := by
  apply advance_rusanov_mem _ model ops (convex_Icc m M) 0 dt u (fun _ => rfl) c hdx hdt
  · exact fun i => ⟨hm i, hM i⟩
  · intro i
    rw [unitSpeed]
    exact (abs_nonneg _).trans (le_max_left _ _)
  · exact fun i => zeroFlux _ _
  · exact fun i h => burgers_bar_mem ⟨hm _, hM _⟩ ⟨hm _, hM _⟩ h
  · rw [unitSpeed]
    have hl := hcfl (prevIdx c)
    rw [nextIdx_prevIdx] at hl
    linarith [hcfl c]

open Schemes.RusanovForwardEuler in
theorem burgers_step_bounds {N : ℕ} [NeZero N] (dx dt : ℝ) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (u : ZMod N → ℝ) (m M : ℝ)
    (hcfl : ∀ i, 2 * (dt * Rusanov.waveSpeed (u i) (u ((grid (N := N)).next i))) ≤ dx)
    (hm : ∀ j, m ≤ u j) (hM : ∀ j, u j ≤ M) (i : ZMod N) :
    m ≤ step dx dt u i ∧ step dx dt u i ≤ M := by
  let c : Fin N := ⟨i.val, i.val_lt⟩
  have repr : (c.val : ZMod N) = i := ZMod.natCast_zmod_val i
  have hb := burgers_bounds dx dt hdx hdt (fun j : Fin N => u j.val) m M
    (fun j => by simpa only [natCast_nextIdx rfl, grid] using hcfl (j.val : ZMod N))
    (fun _ => hm _) (fun _ => hM _) c
  rw [burgersStep, uniformStep_refines _ ops _ _ _ unitFlux unitSpeed _ _ _ _ (fun _ => rfl),
    fv1d_step_eq dx dt hdx hdt, repr] at hb
  exact hb

/-- The area-ignoring legacy driver profile and the unit-area canonical model agree on reals. -/
theorem burgers_profile_eq {N : ℕ} [NeZero N] (dx dt : ℝ) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (u : ZMod N → ℝ) :
    Array.ofFn (burgersStep dx dt (fun j : Fin N => u j.val)) =
      FV1D.Compatibility.uniformBurgersFirstOrder dx dt (FV1D.samples u) := by
  have bridge := FV1D.burgers_refines dx dt hdx hdt u _ rfl
  rw [← FV1D.Compatibility.eulerStepArray_eqGeneric, ← bridge.2, bridge.1]
  apply congrArg Array.ofFn
  funext c
  rw [burgersStep, uniformStep_refines _ ops _ _ _ unitFlux unitSpeed _ _ _ _ (fun _ => rfl),
    fv1d_step_eq dx dt hdx hdt]

theorem burgers_balance {n : ℕ} (dx dt : ℝ) (hdx : 0 < dx) (u : Fin n → ℝ) (observe : ℝ →ₗ[ℝ] ℝ) :
    (∑ c, dx • burgersStep dx dt u c) = ∑ c, dx • u c ∧
    (∑ c, dx * observe (burgersStep dx dt u c)) = ∑ c, dx * observe (u c) :=
  uniformStep_balance model ops _ dx dt hdx u observe

end CFDLean.Exec.FV.Contracts
