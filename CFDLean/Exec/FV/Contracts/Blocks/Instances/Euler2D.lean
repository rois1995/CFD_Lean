import CFDLean.Exec.FV.Contracts.Blocks.Instances.Fluxes
import CFDLean.Exec.FV.Fixed2DCompatibility
import CFDLean.Exec.RealScalar
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Strict Euler admissibility and the exact-real split form of the indexed transfer. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open Mesh2D (Area)
open Mesh2D.Euler (State physical pressure normalMomentum)

def euler2DDomain (γ : ℝ) : Set (State ℝ) :=
  {u | 0 < u 0 ∧ 0 < pressure γ u}

private def internalEnergy (u : State ℝ) : ℝ :=
  u 3 - (u 1 * u 1 + u 2 * u 2) / (2 * u 0)

/-- Internal energy density in the accepted Cartesian Euler component order. -/
@[reducible] def euler2DInternalEnergy : State ℝ → ℝ := internalEnergy

private theorem euler2D_domain_iff (γ : ℝ) (hg : 1 < γ) (u : State ℝ) :
    u ∈ euler2DDomain γ ↔ 0 < u 0 ∧ 0 < internalEnergy u := by
  change (0 < u 0 ∧ 0 < (γ - 1) * internalEnergy u) ↔ _
  rw [mul_pos_iff_of_pos_left (sub_pos.mpr hg)]

private def energyAgainst (u : State ℝ) (v : Area ℝ) : ℝ :=
  u 3 - u 1 * v.1 - u 2 * v.2 + u 0 / 2 * (v.1 ^ 2 + v.2 ^ 2)

private theorem energyAgainst_eq (u : State ℝ) (hρ : 0 < u 0) (v : Area ℝ) :
    energyAgainst u v = internalEnergy u +
      u 0 / 2 * ((v.1 - u 1 / u 0)^2 + (v.2 - u 2 / u 0)^2) := by
  unfold energyAgainst internalEnergy
  field_simp [hρ.ne']
  ring

private theorem weighted_pos {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (total : a + b = 1) (hx : 0 < x) (hy : 0 < y) :
    0 < a * x + b * y := by
  rcases ha.eq_or_lt with h | h
  · have hb' : 0 < b := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos hb' hy)
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)

theorem euler2D_domain_convex (γ : ℝ) (hg : 1 < γ) : Convex ℝ (euler2DDomain γ) := by
  intro u hu v hv a b ha hb total
  obtain ⟨huρ, huE⟩ := (euler2D_domain_iff γ hg u).mp hu
  obtain ⟨hvρ, hvE⟩ := (euler2D_domain_iff γ hg v).mp hv
  let w := a • u + b • v
  have hwρ : 0 < w 0 := weighted_pos ha hb total huρ hvρ
  apply (euler2D_domain_iff γ hg w).mpr
  refine ⟨hwρ, ?_⟩
  let test : Area ℝ := (w 1 / w 0, w 2 / w 0)
  have henergy : energyAgainst w test = internalEnergy w := by
    rw [energyAgainst_eq w hwρ]
    simp [test]
  have weighted : energyAgainst w test = a * energyAgainst u test + b * energyAgainst v test := by
    simp only [energyAgainst, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have pos (x : State ℝ) (hρ : 0 < x 0) (hE : 0 < internalEnergy x) : 0 < energyAgainst x test := by
    rw [energyAgainst_eq x hρ]
    positivity
  rw [← henergy, weighted]
  exact weighted_pos ha hb total (pos u huρ huE) (pos v hvρ hvE)

/-- The gap at the barycentre is the sum of the two nonnegative velocity-square gaps. -/
theorem euler2D_internalEnergy_concave (γ : ℝ) (hg : 1 < γ) :
    ConcaveOn ℝ (euler2DDomain γ) euler2DInternalEnergy := by
  refine ⟨euler2D_domain_convex γ hg, ?_⟩
  intro u hu v hv a b ha hb total
  let w := a • u + b • v
  have hwρ : 0 < w 0 := (euler2D_domain_convex γ hg hu hv ha hb total).1
  let test : Area ℝ := (w 1 / w 0, w 2 / w 0)
  have attained : energyAgainst w test = internalEnergy w := by
    rw [energyAgainst_eq w hwρ]
    simp [test]
  have atTest (x : State ℝ) (hx : 0 < x 0) : internalEnergy x ≤ energyAgainst x test := by
    rw [energyAgainst_eq x hx]
    have nonneg : 0 ≤ x 0 / 2 * ((test.1 - x 1 / x 0)^2 + (test.2 - x 2 / x 0)^2) := by
      positivity
    linarith
  have weighted : energyAgainst w test = a * energyAgainst u test + b * energyAgainst v test := by
    simp only [energyAgainst, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change a * internalEnergy u + b * internalEnergy v ≤ internalEnergy w
  rw [← attained, weighted]
  exact add_le_add (mul_le_mul_of_nonneg_left (atTest u hu.1) ha) (mul_le_mul_of_nonneg_left (atTest v hv.1) hb)

theorem euler2D_pressure_eq_internalEnergy (γ : ℝ) (u : State ℝ) :
    pressure γ u = (γ - 1) * euler2DInternalEnergy u := rfl

theorem euler2D_internalEnergy_pos {γ : ℝ} (hg : 1 < γ) {u : State ℝ} (h : u ∈ euler2DDomain γ) :
    0 < euler2DInternalEnergy u := ((euler2D_domain_iff γ hg u).mp h).2

abbrev euler2DModel (γ : ℝ) (test : State ℝ → Bool) : Model ℝ (Area ℝ) (State ℝ) :=
  Fixed2D.eulerModel γ abs Real.sqrt max (fun u => u ∈ euler2DDomain γ) test

abbrev euler2DTransfer (γ : ℝ) (test : State ℝ → Bool) : NumericalTransfer (Area ℝ) (State ℝ) :=
  Fixed2D.eulerTransfer γ abs Real.sqrt max (fun u => u ∈ euler2DDomain γ) test

@[simp] private theorem state_zero (ρ mx my e : ℝ) : Mesh2D.Euler.state ρ mx my e 0 = ρ := rfl

@[simp] private theorem state_one (ρ mx my e : ℝ) : Mesh2D.Euler.state ρ mx my e 1 = mx := rfl

@[simp] private theorem state_two (ρ mx my e : ℝ) : Mesh2D.Euler.state ρ mx my e 2 = my := rfl

@[simp] private theorem state_three (ρ mx my e : ℝ) : Mesh2D.Euler.state ρ mx my e 3 = e := rfl

theorem euler2D_modelContract (γ : ℝ) (hg : 1 < γ) (test : State ℝ → Bool) :
    ModelContract (euler2DModel γ test) (euler2DDomain γ) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, euler2D_domain_convex γ hg, ?_⟩
  intro a b u
  change physical γ (a + b) u = physical γ a u + physical γ b u
  funext i
  fin_cases i <;>
    change physical γ (a + b) u _ = physical γ a u _ + physical γ b u _ <;>
    simp [physical, normalMomentum, Prod.fst_add, Prod.snd_add] <;> ring

private def normalVelocity (u : State ℝ) (a : Area ℝ) : ℝ := normalMomentum u a / u 0

private def normalSize (a : Area ℝ) : ℝ := Real.sqrt (a.1 * a.1 + a.2 * a.2)

private def sound (γ : ℝ) (u : State ℝ) : ℝ := Real.sqrt (γ * pressure γ u / u 0)

private def endpointRate (γ : ℝ) (a : Area ℝ) (u : State ℝ) : ℝ :=
  |normalVelocity u a| + sound γ u * normalSize a

private theorem normalSize_pos {a : Area ℝ} (ha : a ≠ 0) : 0 < normalSize a := by
  apply Real.sqrt_pos.mpr
  have nonzero : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
    by_contra! h
    exact ha (Prod.ext h.1 h.2)
  rcases nonzero with hx | hy
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hy)

private theorem sound_pos {γ : ℝ} (hg : 1 < γ) {u : State ℝ}
    (hu : u ∈ euler2DDomain γ) : 0 < sound γ u := by
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) hu.2) hu.1)

private theorem endpointRate_pos {γ : ℝ} (hg : 1 < γ) {u : State ℝ} (hu : u ∈ euler2DDomain γ)
    {a : Area ℝ} (ha : a ≠ 0) : 0 < endpointRate γ a u :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos (sound_pos hg hu) (normalSize_pos ha))

/-- Either directional split stays strictly admissible at an endpoint wave-speed bound. -/
private theorem split_admissible {γ : ℝ} (hg : 1 < γ) {u : State ℝ}
    (hu : u ∈ euler2DDomain γ) {a : Area ℝ} (area_ne : a ≠ 0) (rate : ℝ)
    (bound : endpointRate γ a u ≤ rate) (sign : ℝ) (hSign : sign = 1 ∨ sign = -1) :
    u + (sign / rate) • physical γ a u ∈ euler2DDomain γ := by
  have hr : 0 < rate := (endpointRate_pos hg hu area_ne).trans_le bound
  obtain ⟨hρ, hE⟩ := (euler2D_domain_iff γ hg u).mp hu
  let p := pressure γ u
  let v := normalVelocity u a
  let k := sign / rate
  let q := 1 + k * v
  let w := u + k • physical γ a u
  have signSq : sign ^ 2 = 1 := by rcases hSign with rfl | rfl <;> norm_num
  have signed : -|v| ≤ sign * v := by
    rcases hSign with rfl | rfl
    · simpa only [one_mul] using neg_abs_le v
    · simpa only [neg_mul, one_mul] using neg_le_neg (le_abs_self v)
  have qRate : q * rate = rate + sign * v := by
    dsimp only [q, k]
    field_simp [hr.ne']
  have wave : sound γ u * normalSize a ≤ q * rate := by
    change |v| + sound γ u * normalSize a ≤ rate at bound
    rw [qRate]
    linarith
  have wave_pos : 0 < sound γ u * normalSize a := mul_pos (sound_pos hg hu) (normalSize_pos area_ne)
  have hq : 0 < q := pos_of_mul_pos_left (wave_pos.trans_le wave) hr.le
  have normal : normalMomentum u a = u 0 * v := by
    dsimp only [v, normalVelocity]
    field_simp [hρ.ne']
  have density : w 0 = q * u 0 := by
    change u 0 + k * normalMomentum u a = _
    rw [normal]
    dsimp only [q]
    ring
  have mx : w 1 = q * u 1 + k * p * a.1 := by
    change u 1 + k * (u 1 * v + p * a.1) = _
    dsimp only [q]
    ring
  have my : w 2 = q * u 2 + k * p * a.2 := by
    change u 2 + k * (u 2 * v + p * a.2) = _
    dsimp only [q]
    ring
  have energy : w 3 = q * u 3 + k * p * v := by
    change u 3 + k * ((u 3 + p) * v) = _
    dsimp only [q]
    ring
  let areaSq := a.1 * a.1 + a.2 * a.2
  have normMomentum : w 1 * w 1 + w 2 * w 2 =
      q^2 * (u 1 * u 1 + u 2 * u 2) + 2*q*k*p*(u 0 * v) + k^2*p^2*areaSq := by
    rw [mx, my, ← normal]
    unfold normalMomentum areaSq
    ring
  -- The terms linear in the split increment cancel in the internal energy.
  have internal : internalEnergy w = q * internalEnergy u - k^2 * p^2 * areaSq / (2*q*u 0) := by
    unfold internalEnergy
    rw [density, energy, normMomentum]
    field_simp [hq.ne', hρ.ne']
    ring
  have hAreaSq : 0 < areaSq := by
    have hs := normalSize_pos area_ne
    change 0 < Real.sqrt areaSq at hs
    exact Real.sqrt_pos.mp hs
  have soundSq : sound γ u ^ 2 = γ * p / u 0 :=
    Real.sq_sqrt (by have hp := hu.2; change 0 < p at hp; positivity)
  have sizeSq : normalSize a ^ 2 = areaSq := Real.sq_sqrt hAreaSq.le
  have waveSq : (sound γ u * normalSize a)^2 ≤ (q * rate)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr wave) (show 0 ≤ q * rate + sound γ u * normalSize a by positivity)]
  have hp : 0 < p := hu.2
  have hpEq : p = (γ - 1) * internalEnergy u := rfl
  have strict : p^2 * areaSq < 2 * u 0 * internalEnergy u * (q * rate)^2 := by
    calc
      p^2 * areaSq = ((γ - 1) * internalEnergy u) * p * areaSq := by rw [← hpEq]; ring
      _ < (2 * γ * internalEnergy u) * p * areaSq := by
        have hg2 : γ - 1 < 2 * γ := by linarith
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hg2 hE) hp) hAreaSq
      _ = 2 * u 0 * internalEnergy u * (sound γ u * normalSize a)^2 := by
        rw [mul_pow, soundSq, sizeSq]
        field_simp [hρ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left waveSq (by positivity)
  apply (euler2D_domain_iff γ hg w).mpr
  refine ⟨density ▸ mul_pos hq hρ, ?_⟩
  rw [internal, sub_pos, div_lt_iff₀ (by positivity)]
  have scaled := (div_lt_iff₀ (sq_pos_of_pos hr)).2 (show p^2 * areaSq <
      (q * internalEnergy u * (2*q*u 0)) * rate^2 by
    calc
      _ < 2 * u 0 * internalEnergy u * (q * rate)^2 := strict
      _ = _ := by ring)
  calc
    k^2 * p^2 * areaSq = p^2 * areaSq / rate^2 := by
      dsimp only [k]
      rw [div_pow, signSq]
      ring
    _ < _ := scaled

def euler2DSplitRate (γ : ℝ) (test : State ℝ → Bool) (a : Area ℝ) (L R : State ℝ) : ℝ :=
  (euler2DModel γ test).speed a L R / 2

theorem euler2D_fluxContract (γ : ℝ) (hg : 1 < γ) (test : State ℝ → Bool) :
    FluxContract (euler2DModel γ test) (euler2DDomain γ) (euler2DTransfer γ test)
      (euler2DSplitRate γ test) (1/2) := by
  have zeroFlux (u : State ℝ) : physical γ 0 u = 0 := by
    funext i
    fin_cases i <;>
      change physical γ 0 u _ = 0 <;> simp [physical, normalMomentum]
  have zeroSpeed (L R : State ℝ) : (euler2DModel γ test).speed 0 L R = 0 := by
    simp [Fixed2D.eulerModel, Mesh2D.Euler.model, Mesh2D.Euler.waveSpeed, normalMomentum]
  have formula (a : Area ℝ) (L R : State ℝ) :
      euler2DTransfer γ test a L R = (1/2 : ℝ) • (physical γ a L + physical γ a R) -
        ((euler2DModel γ test).speed a L R * (1/2)) • (R - L) :=
    rusanov_eq_real _ (euler2D_modelContract γ hg test).ops a L R
  have left (a : Area ℝ) (L R : State ℝ) :
      endpointRate γ a L ≤ (euler2DModel γ test).speed a L R := le_max_left _ _
  have right (a : Area ℝ) (L R : State ℝ) :
      endpointRate γ a R ≤ (euler2DModel γ test).speed a L R := le_max_right _ _
  have positive (a : Area ℝ) (L R : State ℝ) (ha : a ≠ 0) (hL : L ∈ euler2DDomain γ) :
      0 < (euler2DModel γ test).speed a L R := (endpointRate_pos hg hL ha).trans_le (left a L R)
  have nonneg (a : Area ℝ) {L R : State ℝ} (hL : L ∈ euler2DDomain γ) (_ : R ∈ euler2DDomain γ) :
      0 ≤ euler2DSplitRate γ test a L R := by
    by_cases ha : a = 0
    · subst a
      simp [euler2DSplitRate, zeroSpeed]
    · exact (div_pos (positive a L R ha hL) (by norm_num)).le
  refine ⟨nonneg, ?_, ?_⟩
  · intro a L R hL hR
    by_cases ha : a = 0
    · subst a
      refine ⟨0, ⟨le_rfl, nonneg 0 hL hR⟩, L, hL, ?_⟩
      rw [formula]
      change _ = (1/2 : ℝ) • physical γ 0 L + (0 : ℝ) • (L - L)
      simp [zeroFlux, zeroSpeed]
    · let speed := (euler2DModel γ test).speed a L R
      have speedPositive : 0 < speed := positive a L R ha hL
      refine ⟨speed/2, ⟨nonneg a hL hR, le_rfl⟩, R + (-1/speed) • physical γ a R,
        split_admissible hg hR ha speed (right a L R) (-1) (.inr rfl), ?_⟩
      rw [formula]
      change (1/2 : ℝ) • (physical γ a L + physical γ a R) - (speed * (1/2)) • (R - L) =
        (1/2 : ℝ) • physical γ a L + (speed/2) • (L - (R + (-1/speed) • physical γ a R))
      match_scalars <;> field_simp [speedPositive.ne']
  · intro a L R hL hR
    by_cases ha : a = 0
    · subst a
      refine ⟨0, ⟨le_rfl, nonneg 0 hL hR⟩, R, hR, ?_⟩
      rw [formula]
      change _ = (1/2 : ℝ) • physical γ 0 R - (0 : ℝ) • (R - R)
      simp [zeroFlux, zeroSpeed]
    · let speed := (euler2DModel γ test).speed a L R
      have speedPositive : 0 < speed := positive a L R ha hL
      refine ⟨speed/2, ⟨nonneg a hL hR, le_rfl⟩, L + (1/speed) • physical γ a L,
        split_admissible hg hL ha speed (left a L R) 1 (.inl rfl), ?_⟩
      rw [formula]
      change (1/2 : ℝ) • (physical γ a L + physical γ a R) - (speed * (1/2)) • (R - L) =
        (1/2 : ℝ) • physical γ a R - (speed/2) • (R - (L + (1/speed) • physical γ a L))
      match_scalars <;> field_simp [speedPositive.ne']

end CFDLean.Exec.FV.Contracts.Blocks
