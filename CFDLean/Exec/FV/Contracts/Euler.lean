import CFDLean.Exec.FV.Contracts.PeriodicBindings
import CFDLean.Exec.FV.EulerCompatibility
import CFDLean.Schemes.Euler.FV1DPositivity

noncomputable section
namespace CFDLean.Exec.FV.Contracts

open Euler1D

abbrev eulerModel (γ : ℝ) := Instances.euler γ Real.sqrt
theorem eulerOps (γ : ℝ) : RealStateOps (eulerModel γ) := ⟨rfl, rfl, rfl, rfl⟩

private theorem unitFlux (γ : ℝ) : (eulerModel γ).flux 1 = flux γ := by
  funext x k
  change 1 * (FV1D.euler 1 2 γ abs Real.sqrt max).flux x k = _
  rw [one_mul]
  fin_cases k <;> simp [FV1D.euler, FV1D.pressure, flux, decode, encode, physicalFlux,
    Conservative.pressure, squareSum, dot, pow_two, Matrix.cons_val_two]

theorem euler_unitSpeed (γ : ℝ) : (eulerModel γ).speed 1 = speed γ := by
  funext x y
  change |(1 : ℝ)| * (FV1D.euler 1 2 γ abs Real.sqrt max).speed x y = _
  rw [abs_one, one_mul]
  simp [FV1D.euler, FV1D.pressure, speed, endpointSpeed, decode, Conservative.pressure, squareSum, pow_two]

abbrev eulerStep {n : ℕ} (γ dx dt : ℝ) (u : Fin n → Vector 3) : Fin n → Vector 3 :=
  uniformStep (eulerModel γ) (conservedComponents ℝ 3) dx dt u

def eulerCFL {n : ℕ} (γ dx dt : ℝ) (u : Fin n → Vector 3) : Prop :=
  ∀ c, dt*(speed γ (u (prevIdx c)) (u c) + speed γ (u c) (u (nextIdx c))) ≤ 2*dx

theorem eulerDomain_convex (γ : ℝ) (hg : 1 < γ) : Convex ℝ {x : Vector 3 | (decode x).Admissible γ} :=
  fun _ hx _ hy _ _ ha hb hs => blend_admissible hg ha hb hs hx hy

/-- An incoming positive and outgoing negative flux split retain the accepted factor two. -/
theorem euler_split_update {n : ℕ} (γ dx dt : ℝ) (u : Fin n → Vector 3) (c : Fin n)
    (ha : 0 < speed γ (u (prevIdx c)) (u c)) (hb : 0 < speed γ (u c) (u (nextIdx c))) :
    let L := u (prevIdx c)
    let C := u c
    let R := u (nextIdx c)
    let a := speed γ L C
    let b := speed γ C R
    let s := dt/dx
    eulerStep γ dx dt u c = (1-s*(a+b)/2) • C +
      (s*a/2) • (L + (1/a) • flux γ L) + (s*b/2) • (R + (-(1/b)) • flux γ R) := by
  dsimp only
  rw [eulerStep, uniformStep, advance_firstOrder _ _ (eulerOps γ) _ _ _ _ (fun _ => rfl)]
  simp only [rusanov_eq _ (eulerOps γ), unitFlux, euler_unitSpeed]
  match_scalars <;> field_simp [ha.ne', hb.ne'] <;> ring

theorem euler_admissible {n : ℕ} (γ dx dt : ℝ) (hg : 1 < γ) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (u : Fin n → Vector 3) (hu : ∀ c, (decode (u c)).Admissible γ)
    (hcfl : eulerCFL γ dx dt u) (c : Fin n) : (decode (eulerStep γ dx dt u c)).Admissible γ := by
  let L := u (prevIdx c)
  let C := u c
  let R := u (nextIdx c)
  let a := speed γ L C
  let b := speed γ C R
  let s := dt/dx
  have ha : 0 < a := faceSpeed_pos hg (hu (prevIdx c))
  have hb : 0 < b := faceSpeed_pos hg (hu c)
  have hs : 0 ≤ s := div_nonneg hdt hdx.le
  let w : Fin 3 → ℝ := ![1-s*(a+b)/2, s*a/2, s*b/2]
  let z : Fin 3 → Vector 3 := ![C, L+(1/a) • flux γ L, R+(-(1/b)) • flux γ R]
  change eulerStep γ dx dt u c ∈ {x : Vector 3 | (decode x).Admissible γ}
  apply advance_mem_of_decomposition _ _ (eulerDomain_convex γ hg) _ _ _ _ c Finset.univ w z
  · rw [← uniformStep, ← eulerStep, euler_split_update _ _ _ _ _ ha hb]
    simp [Fin.sum_univ_three, w, z, s, a, b, C, L, R]
  · intro j _
    fin_cases j
    · have h := hcfl c
      change dt*(a+b) ≤ 2*dx at h
      change 0 ≤ 1 - s*(a+b)/2
      have bound : s*(a+b) ≤ 2 := by
        change dt/dx*(a+b) ≤ 2
        rwa [div_mul_eq_mul_div, div_le_iff₀ hdx]
      linarith
    · exact div_nonneg (mul_nonneg hs ha.le) (by norm_num)
    · exact div_nonneg (mul_nonneg hs hb.le) (by norm_num)
  · simp [Fin.sum_univ_three, w]; ring
  · intro j _
    fin_cases j
    · exact hu c
    · exact splitState_admissible hg L (hu _) a _ (le_max_left _ _) (Or.inl rfl)
    · exact splitState_admissible hg R (hu _) b _ (le_max_right _ _) (Or.inr rfl)

theorem euler_step_admissible {N : ℕ} [NeZero N] (γ dx dt : ℝ) (hg : 1 < γ) (hdx : 0 < dx)
    (hdt : 0 ≤ dt) (U : ZMod N → Conservative 1) (hU : ∀ j, (U j).Admissible γ)
    (hcfl : ∀ j, dt*(rightSpeed γ U ((Periodic.zmodGrid N).prev j)+rightSpeed γ U j) ≤ 2*dx)
    (i : ZMod N) : (step γ dx dt U i).Admissible γ := by
  let u := fun c : Fin N => encode (U c.val)
  let c : Fin N := ⟨i.val, i.val_lt⟩
  have repr : (c.val : ZMod N) = i := ZMod.natCast_zmod_val i
  have valid j : (decode (u j)).Admissible γ := by simpa [u] using hU (j.val : ZMod N)
  have localCFL : eulerCFL γ dx dt u := by
    intro j
    simpa only [rightSpeed, u, natCast_prevIdx rfl, natCast_nextIdx rfl, Periodic.Grid.next_prev] using hcfl (j.val : ZMod N)
  have bound := euler_admissible γ dx dt hg hdx hdt u valid localCFL c
  rw [eulerStep, uniformStep_refines _ (eulerOps γ) _ _ _ (unitFlux γ) (euler_unitSpeed γ) dx dt
    (fun j => encode (U j)) c (fun _ => rfl), repr] at bound
  exact bound

/-- The selected canonical update agrees with the existing first-order real Euler driver profile. -/
theorem euler_profile_eq {N : ℕ} [NeZero N] (γ dx dt : ℝ) (hg : 1 < γ) (hdx : 0 < dx)
    (hdt : 0 ≤ dt) (U : ZMod N → Conservative 1) (hU : ∀ j, (U j).Admissible γ) :
    Array.ofFn (eulerStep γ dx dt (fun j : Fin N => encode (U j.val))) =
      FV1D.Compatibility.eulerProfileForward .firstOrder (.uniform dx) γ Real.sqrt
        (eulerModel γ).testAdmissible dt (FV1D.samples (fun j => encode (U j))) := by
  rw [← FV1D.Compatibility.eulerForwardEuler_eqGeneric]
  have refines := FV1D.euler_refines γ dx dt hg hdx hdt U hU _ rfl
  change _ = FV1D.eulerForwardEuler .firstOrder (.uniform dx) γ Real.sqrt
    (eulerModel γ).testAdmissible dt _
  rw [show FV1D.eulerForwardEuler .firstOrder (.uniform dx) γ Real.sqrt
      (eulerModel γ).testAdmissible dt (FV1D.samples (fun j => encode (U j))) =
        FV1D.samples (fun j => encode (step γ dx dt U j)) from refines]
  apply congrArg Array.ofFn
  funext c
  rw [eulerStep, uniformStep_refines _ (eulerOps γ) _ _ _ (unitFlux γ) (euler_unitSpeed γ) dx dt
    (fun j => encode (U j)) c (fun _ => rfl)]
  simp [step]

theorem euler_balance {n : ℕ} (γ dx dt : ℝ) (hdx : 0 < dx) (u : Fin n → Vector 3)
    (observe : Vector 3 →ₗ[ℝ] ℝ) :
    (∑ c, dx • eulerStep γ dx dt u c) = ∑ c, dx • u c ∧
    (∑ c, dx * observe (eulerStep γ dx dt u c)) = ∑ c, dx * observe (u c) :=
  uniformStep_balance _ (eulerOps γ) _ dx dt hdx u observe

end CFDLean.Exec.FV.Contracts
