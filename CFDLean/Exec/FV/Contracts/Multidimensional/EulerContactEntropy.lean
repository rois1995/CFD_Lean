import CFDLean.Exec.FV.Contracts.Multidimensional.EulerEntropyCell

/-! The two-state entropy condition holds on a constant-pressure, constant-velocity contact. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open Mesh2D (Area)
open Mesh2D.Euler (State state)

def eulerContact (gamma pressure : ℝ) (velocity : Area ℝ) (density : ℝ) : State ℝ :=
  state density (density * velocity.1) (density * velocity.2)
    (pressure / (gamma - 1) + density / 2 * (velocity.1^2 + velocity.2^2))

def contactNormalVelocity (normal velocity : Area ℝ) : ℝ :=
  velocity.1 * normal.1 + velocity.2 * normal.2

@[simp] theorem eulerContact_density (g p : ℝ) (v : Area ℝ) (r : ℝ) : eulerContact g p v r 0 = r := rfl

theorem eulerContact_pressure {gamma : ℝ} (hg : 1 < gamma) (p : ℝ) (v : Area ℝ) {r : ℝ} (_hr : 0 < r) :
    Mesh2D.Euler.pressure gamma (eulerContact gamma p v r) = p := by
  change (gamma - 1) * (p / (gamma - 1) + r / 2 * (v.1^2 + v.2^2) -
    ((r * v.1)*(r * v.1) + (r * v.2)*(r * v.2)) / (2 * r)) = p
  field_simp [_hr.ne', (sub_pos.mpr hg).ne']
  ring

theorem eulerContact_admissible {gamma p r : ℝ} (hg : 1 < gamma) (hp : 0 < p) (hr : 0 < r) (v : Area ℝ) :
    eulerContact gamma p v r ∈ Blocks.euler2DDomain gamma :=
  ⟨hr, (eulerContact_pressure hg p v hr).symm ▸ hp⟩

theorem eulerContact_normalVelocity (gamma p : ℝ) (normal v : Area ℝ) {r : ℝ} (hr : 0 < r) :
    Mesh2D.Euler.normalMomentum (eulerContact gamma p v r) normal / (eulerContact gamma p v r) 0 =
      contactNormalVelocity normal v := by
  change (r * v.1 * normal.1 + r * v.2 * normal.2) / r = v.1 * normal.1 + v.2 * normal.2
  field_simp [hr.ne']

/-- The conservative contact is affine in density with pressure and velocity fixed. -/
theorem eulerContact_mix (gamma p : ℝ) (v : Area ℝ) (r s a b : ℝ) (total : a + b = 1) :
    a • eulerContact gamma p v r + b • eulerContact gamma p v s = eulerContact gamma p v (a*r + b*s) := by
  funext k
  fin_cases k
  · rfl
  · change a * (r * v.1) + b * (s * v.1) = (a*r + b*s) * v.1
    ring
  · change a * (r * v.2) + b * (s * v.2) = (a*r + b*s) * v.2
    ring
  · change a * (p / (gamma - 1) + r / 2 * (v.1^2 + v.2^2)) +
      b * (p / (gamma - 1) + s / 2 * (v.1^2 + v.2^2)) =
      p / (gamma - 1) + (a*r + b*s) / 2 * (v.1^2 + v.2^2)
    linear_combination (p / (gamma - 1)) * total

theorem eulerContact_fluxDifference {gamma : ℝ} (hg : 1 < gamma) (p : ℝ) (normal v : Area ℝ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Mesh2D.Euler.physical gamma normal (eulerContact gamma p v s) -
      Mesh2D.Euler.physical gamma normal (eulerContact gamma p v r) =
    contactNormalVelocity normal v • (eulerContact gamma p v s - eulerContact gamma p v r) := by
  dsimp only [Mesh2D.Euler.physical]
  rw [eulerContact_normalVelocity gamma p normal v hs, eulerContact_normalVelocity gamma p normal v hr,
    eulerContact_pressure hg p v hs, eulerContact_pressure hg p v hr]
  funext k
  fin_cases k
  · change s * v.1 * normal.1 + s * v.2 * normal.2 - (r * v.1 * normal.1 + r * v.2 * normal.2) =
      contactNormalVelocity normal v * (s - r)
    unfold contactNormalVelocity
    ring
  · change s * v.1 * contactNormalVelocity normal v + p * normal.1 -
      (r * v.1 * contactNormalVelocity normal v + p * normal.1) =
      contactNormalVelocity normal v * (s * v.1 - r * v.1)
    ring
  · change s * v.2 * contactNormalVelocity normal v + p * normal.2 -
      (r * v.2 * contactNormalVelocity normal v + p * normal.2) =
      contactNormalVelocity normal v * (s * v.2 - r * v.2)
    ring
  · change ((eulerContact gamma p v s) 3 + p) * contactNormalVelocity normal v -
      ((eulerContact gamma p v r) 3 + p) * contactNormalVelocity normal v =
      contactNormalVelocity normal v * ((eulerContact gamma p v s) 3 - (eulerContact gamma p v r) 3)
    ring

theorem eulerContact_bar {gamma : ℝ} (hg : 1 < gamma) (p : ℝ) (normal v : Area ℝ)
    {r s rate : ℝ} (hr : 0 < r) (hs : 0 < s) (speed : 0 < rate) :
    let a := (1 + contactNormalVelocity normal v / rate) / 2
    let b := (1 - contactNormalVelocity normal v / rate) / 2
    rusanovBar (Mesh2D.Euler.physical gamma normal) rate (eulerContact gamma p v r) (eulerContact gamma p v s) =
      eulerContact gamma p v (a*r + b*s) := by
  dsimp only
  rw [← eulerContact_mix gamma p v r s _ _ (by ring), rusanovBar, eulerContact_fluxDifference hg p normal v hr hs]
  funext k
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  field_simp [speed.ne']
  ring

theorem eulerContact_entropyValue {gamma : ℝ} (hg : 1 < gamma) (p : ℝ) (v : Area ℝ) {r : ℝ} (hr : 0 < r) :
    physicalEulerEntropy gamma (eulerContact gamma p v r) = gamma * (r * Real.log r) - r * Real.log p := by
  rw [physicalEulerEntropy, eulerContact_pressure hg p v hr, eulerContact_density]
  ring

theorem eulerContact_strict_entropy {gamma : ℝ} (hg : 1 < gamma) (p : ℝ) (v : Area ℝ) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun d => physicalEulerEntropy gamma (eulerContact gamma p v d)) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro r hr s hs different a b ha hb total
  have hr' : 0 < r := hr
  have hs' : 0 < s := hs
  have h := Real.strictConvexOn_mul_log.2
    (show r ∈ Set.Ici 0 from hr'.le) (show s ∈ Set.Ici 0 from hs'.le) different ha hb total
  simp only [smul_eq_mul] at h
  have strict := mul_lt_mul_of_pos_left h (show 0 < gamma by linarith)
  change physicalEulerEntropy gamma (eulerContact gamma p v (a*r + b*s)) <
    a * physicalEulerEntropy gamma (eulerContact gamma p v r) +
      b * physicalEulerEntropy gamma (eulerContact gamma p v s)
  rw [eulerContact_entropyValue hg p v (by positivity), eulerContact_entropyValue hg p v hr',
    eulerContact_entropyValue hg p v hs']
  nlinarith only [strict]

theorem eulerContact_faceEntropy {gamma p rate r s : ℝ} (hg : 1 < gamma) (hp : 0 < p) (hr : 0 < r) (hs : 0 < s)
    (normal v : Area ℝ) (speed : 0 < rate) (dominates : |contactNormalVelocity normal v| ≤ rate) :
    RusanovFaceEntropy (Blocks.euler2DDomain gamma) (physicalEulerEntropy gamma) (Mesh2D.Euler.physical gamma normal)
      (eulerEntropyFlux gamma normal) rate (eulerContact gamma p v r) (eulerContact gamma p v s) := by
  let a := (1 + contactNormalVelocity normal v / rate) / 2
  let b := (1 - contactNormalVelocity normal v / rate) / 2
  have total : a + b = 1 := by dsimp [a, b]; ring
  have plus : -1 ≤ contactNormalVelocity normal v / rate := (le_div_iff₀ speed).2 (by
    linarith [neg_abs_le (contactNormalVelocity normal v)])
  have minus : contactNormalVelocity normal v / rate ≤ 1 := (div_le_iff₀ speed).2 (by
    linarith [le_abs_self (contactNormalVelocity normal v)])
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have left := eulerContact_admissible hg hp hr v
  have right := eulerContact_admissible hg hp hs v
  have combo := (Blocks.euler2D_domain_convex gamma hg) left right ha hb total
  have jensen := (physicalEulerEntropy_convex hg).2 left right ha hb total
  rw [eulerContact_mix gamma p v r s a b total] at combo jensen
  unfold RusanovFaceEntropy
  rw [eulerContact_bar hg p normal v hr hs speed]
  refine ⟨combo, jensen.trans_eq ?_⟩
  unfold eulerEntropyFlux
  rw [eulerContact_normalVelocity gamma p normal v hr, eulerContact_normalVelocity gamma p normal v hs]
  simp only [smul_eq_mul, a, b]
  field_simp [speed.ne']
  ring

end CFDLean.Exec.FV.Contracts.Multidimensional
