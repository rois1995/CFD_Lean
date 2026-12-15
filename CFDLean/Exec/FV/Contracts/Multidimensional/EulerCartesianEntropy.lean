import CFDLean.Exec.FV.Contracts.Multidimensional.EulerContactEntropy
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerSSPEntropy
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianChecker
import CFDLean.Exec.FV.Contracts.Entropy.CartesianWenoBalance

/-! Exact first-order Euler entropy for the shared Cartesian area-integrated Rusanov flux. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open Mesh2D (Values Area)
open Mesh2D.Euler (State physical waveSpeed normalMomentum pressure)
open CFDLean.PeriodicMesh2D (Cell Face cellIndex faceIndex neighbor)
open scoped BigOperators

variable {n : Nat}

def cartesianEulerNormal (d : Fin 2) : Area ℝ :=
  if d = 0 then (1, 0) else (0, 1)

def eulerUnitRate (g : ℝ) (normal : Area ℝ) : State ℝ → State ℝ → ℝ :=
  waveSpeed g abs Real.sqrt max normal

def cartesianEulerFaceEntropy (g : ℝ) (d : Fin 2) (l r : State ℝ) : Prop :=
  let axis := cartesianEulerNormal d
  RusanovFaceEntropy (Blocks.euler2DDomain g) (physicalEulerEntropy g) (physical g axis)
    (eulerEntropyFlux g axis) (eulerUnitRate g axis l r) l r

def cartesianEulerQ (g : ℝ) (d : Fin 2) (l r : State ℝ) : ℝ :=
  let axis := cartesianEulerNormal d
  rusanovEntropyFlux (physicalEulerEntropy g) (eulerEntropyFlux g axis) (eulerUnitRate g axis l r) l r

theorem eulerPhysical_scaled (g q : ℝ) (normal : Area ℝ) (u : State ℝ) :
    physical g (q * normal.1, q * normal.2) u = q • physical g normal u := by
  have mass : normalMomentum u (q * normal.1, q * normal.2) = q * normalMomentum u normal := by
    simp only [normalMomentum]
    ring
  dsimp only [physical]
  rw [mass]
  funext k
  fin_cases k
  · rfl
  · change u 1 * (q * normalMomentum u normal / u 0) + pressure g u * (q * normal.1) =
      q * (u 1 * (normalMomentum u normal / u 0) + pressure g u * normal.1)
    simp only [div_eq_mul_inv]
    ring
  · change u 2 * (q * normalMomentum u normal / u 0) + pressure g u * (q * normal.2) =
      q * (u 2 * (normalMomentum u normal / u 0) + pressure g u * normal.2)
    simp only [div_eq_mul_inv]
    ring
  · change (u 3 + pressure g u) * (q * normalMomentum u normal / u 0) =
      q * ((u 3 + pressure g u) * (normalMomentum u normal / u 0))
    simp only [div_eq_mul_inv]
    ring

theorem eulerWaveSpeed_scaled (g : ℝ) {q : ℝ} (hq : 0 ≤ q) (normal : Area ℝ) (l r : State ℝ) :
    eulerUnitRate g (q * normal.1, q * normal.2) l r = q * eulerUnitRate g normal l r := by
  have length : Real.sqrt ((q * normal.1)*(q * normal.1) + (q * normal.2)*(q * normal.2)) =
      q * Real.sqrt (normal.1*normal.1 + normal.2*normal.2) := by
    rw [show (q * normal.1)*(q * normal.1) + (q * normal.2)*(q * normal.2) =
      q^2 * (normal.1*normal.1 + normal.2*normal.2) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq]
  have endpoint (u : State ℝ) :
      |normalMomentum u (q * normal.1, q * normal.2) / u 0| +
        Real.sqrt (g * pressure g u / u 0) *
          Real.sqrt ((q * normal.1)*(q * normal.1) + (q * normal.2)*(q * normal.2)) =
      q * (|normalMomentum u normal / u 0| + Real.sqrt (g * pressure g u / u 0) *
        Real.sqrt (normal.1*normal.1 + normal.2*normal.2)) := by
    rw [length, show normalMomentum u (q * normal.1, q * normal.2) / u 0 =
      q * (normalMomentum u normal / u 0) by simp only [normalMomentum, div_eq_mul_inv]; ring,
      abs_mul, abs_of_nonneg hq]
    ring
  simp only [eulerUnitRate, waveSpeed, endpoint, mul_max_of_nonneg _ _ hq]

theorem eulerUnitRate_symmetric (g : ℝ) (normal : Area ℝ) (l r : State ℝ) :
    eulerUnitRate g normal l r = eulerUnitRate g normal r l := max_comm _ _

theorem eulerPhysical_reverse (g : ℝ) (normal : Area ℝ) (u : State ℝ) :
    physical g (-normal.1, -normal.2) u = -physical g normal u := by
  have scaled := eulerPhysical_scaled g (-1) normal u
  simpa only [neg_mul, one_mul, neg_one_smul] using scaled

theorem eulerEntropyFlux_reverse (g : ℝ) (normal : Area ℝ) (u : State ℝ) :
    eulerEntropyFlux g (-normal.1, -normal.2) u = -eulerEntropyFlux g normal u := by
  simp only [eulerEntropyFlux, normalMomentum, div_eq_mul_inv]
  ring

theorem cartesianEulerNormal_length (d : Fin 2) :
    Real.sqrt ((cartesianEulerNormal d).1 ^ 2 + (cartesianEulerNormal d).2 ^ 2) = 1 := by
  fin_cases d <;> norm_num [cartesianEulerNormal]

theorem cartesianEulerRate_positive {g : ℝ} (hg : 1 < g) (d : Fin 2)
    {l r : State ℝ} (hl : l ∈ Blocks.euler2DDomain g) :
    0 < eulerUnitRate g (cartesianEulerNormal d) l r := by
  have sound := Real.sqrt_pos.mpr (div_pos (mul_pos (show 0 < g by linarith) hl.2) hl.1)
  have length := cartesianEulerNormal_length d
  simp only [eulerUnitRate, waveSpeed, ← pow_two, length, mul_one]
  exact (add_pos_of_nonneg_of_pos (abs_nonneg _) sound).trans_le (le_max_left _ _)

/-- The unscaled contact reaches the same genuine characteristic-speed gate as the accepted driver. -/
theorem cartesianEulerContact_face {g p l r : ℝ} (hg : 1 < g) (hp : 0 < p) (hl : 0 < l) (hr : 0 < r)
    (d : Fin 2) (v : Area ℝ) :
    cartesianEulerFaceEntropy g d (eulerContact g p v l) (eulerContact g p v r) := by
  let axis := cartesianEulerNormal d
  have left := eulerContact_admissible hg hp hl v
  have positive := cartesianEulerRate_positive hg d (r := eulerContact g p v r) left
  apply eulerContact_faceEntropy hg hp hl hr axis v positive
  have len := cartesianEulerNormal_length d
  unfold eulerUnitRate waveSpeed
  dsimp only
  apply le_trans _ (le_max_left _ _)
  rw [eulerContact_normalVelocity g p axis v hl]
  exact le_add_of_nonneg_right (by positivity)

theorem eulerCartesianRusanov_unpack (g : ℝ) (area : Area ℝ)
    (l r : CartesianEuler.State ℝ) :
    (rusanov (realEulerCartesianModel g) (1 / 2) area l r).get =
      rusanovTransfer (physical g area) (eulerUnitRate g area l.get r.get) l.get r.get := by
  let m := realEulerCartesianModel g
  have sub (x y : CartesianEuler.State ℝ) : (m.sub x y).get = x.get - y.get :=
    CartesianEuler.unpack_pack _
  have add (x y : CartesianEuler.State ℝ) : (m.add x y).get = x.get + y.get :=
    CartesianEuler.unpack_pack _
  have scale (a : ℝ) (x : CartesianEuler.State ℝ) : (m.scale a x).get = a • x.get :=
    CartesianEuler.unpack_pack _
  have flux (x : CartesianEuler.State ℝ) : (m.flux area x).get = physical g area x.get :=
    CartesianEuler.unpack_pack _
  change (m.sub (m.scale (1 / 2) (m.add (m.flux area l) (m.flux area r)))
    (m.scale (m.speed area l r * (1 / 2)) (m.sub r l))).get = _
  rw [sub, scale, scale, add, flux, flux, sub]
  funext k
  change 1 / 2 * (physical g area l.get k + physical g area r.get k) -
    eulerUnitRate g area l.get r.get * (1 / 2) * (r.get k - l.get k) = _
  simp only [rusanovTransfer, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem eulerCartesianRusanov_area (g : ℝ) {q : ℝ} (hq : 0 ≤ q) (normal : Area ℝ) (l r : State ℝ) :
    rusanovTransfer (physical g (q * normal.1, q * normal.2))
      (eulerUnitRate g (q * normal.1, q * normal.2) l r) l r =
      q • rusanovTransfer (physical g normal) (eulerUnitRate g normal l r) l r := by
  rw [eulerWaveSpeed_scaled g hq]
  funext k
  simp only [rusanovTransfer, eulerPhysical_scaled, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

end CFDLean.Exec.FV.Contracts.Multidimensional
