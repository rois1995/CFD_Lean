import CFDLean.Exec.FV.Contracts.EulerBoundary.Open
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The entropy tangent and the interior part of the outward boundary ledger. -/

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Mesh2D (Area)
open Mesh2D.Euler (State physical pressure)
open Multidimensional

private noncomputable def line (u v : State ℝ) (t : ℝ) : State ℝ :=
  fun i => u i + t * v i

theorem entropy_directional (gamma : ℝ) (u v : State ℝ)
    (hρ : u 0 ≠ 0) (hp : pressure gamma u ≠ 0) :
    HasDerivAt (fun t => physicalEulerEntropy gamma (line u v t))
      (statePairing (entropyVariables gamma u) v) 0 := by
  have coord (i : Fin 4) : HasDerivAt (fun t => line u v t i) (v i) 0 := by
    have deriv := (hasDerivAt_const (0 : ℝ) (u i)).add ((hasDerivAt_id 0).mul_const (v i))
    convert deriv using 1
    · rfl
    · simp

  have origin : line u v 0 = u := by funext i; simp [line]
  have den := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).mul (coord 0)
  have kinetic := (((coord 1).mul (coord 1)).add ((coord 2).mul (coord 2))).div den
    (by change 2 * line u v 0 0 ≠ 0; rw [origin]; exact mul_ne_zero (by norm_num) hρ)
  have pr := (hasDerivAt_const (0 : ℝ) (gamma - 1)).mul ((coord 3).sub kinetic)
  have pressureLog := pr.log (by change pressure gamma (line u v 0) ≠ 0; rwa [origin])
  have densityLog := (coord 0).log (by rw [origin]; exact hρ)
  have s := pressureLog.sub ((hasDerivAt_const (0 : ℝ) gamma).mul densityLog)
  have eta := (coord 0).neg.mul s
  convert eta using 1
  · rfl
  · unfold statePairing entropyVariables
    have w0 : ∀ a b c d : ℝ, Mesh2D.Euler.state a b c d 0 = a := fun _ _ _ _ => rfl
    have w1 : ∀ a b c d : ℝ, Mesh2D.Euler.state a b c d 1 = b := fun _ _ _ _ => rfl
    have w2 : ∀ a b c d : ℝ, Mesh2D.Euler.state a b c d 2 = c := fun _ _ _ _ => rfl
    have w3 : ∀ a b c d : ℝ, Mesh2D.Euler.state a b c d 3 = d := fun _ _ _ _ => rfl
    simp only [w0, w1, w2, w3, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.neg_apply,
      origin, zero_mul, zero_add]
    have pdef : (gamma-1)*(u 3-(u 1*u 1 + u 2*u 2)/(2*u 0)) = pressure gamma u := rfl
    rw [pdef]
    field_simp [hρ, hp]
    ring

theorem physicalEntropy_tangent {gamma : ℝ} (hg : 1 < gamma) {u v : State ℝ}
    (hu : u ∈ Blocks.euler2DDomain gamma) (hv : v ∈ Blocks.euler2DDomain gamma) :
    statePairing (entropyVariables gamma u) (v-u) ≤
      physicalEulerEntropy gamma v - physicalEulerEntropy gamma u := by
  let affine : ℝ →ᵃ[ℝ] State ℝ := AffineMap.lineMap u v
  have origin : affine 0 = u := AffineMap.lineMap_apply_zero u v
  have endpoint : affine 1 = v := AffineMap.lineMap_apply_one u v
  have path : (fun t => physicalEulerEntropy gamma (line u (v-u) t)) =
      (physicalEulerEntropy gamma ∘ affine) := by
    funext t
    congr 1
    rw [show affine t = t • (v-u) + u from AffineMap.lineMap_apply_module' u v t, add_comm]
    rfl
  have valid0 : (0 : ℝ) ∈ affine ⁻¹' Blocks.euler2DDomain gamma := by
    change affine 0 ∈ Blocks.euler2DDomain gamma
    rwa [origin]
  have valid1 : (1 : ℝ) ∈ affine ⁻¹' Blocks.euler2DDomain gamma := by
    change affine 1 ∈ Blocks.euler2DDomain gamma
    rwa [endpoint]
  have derivative := entropy_directional gamma u (v-u) hu.1.ne' hu.2.ne'
  rw [path] at derivative
  have bound := ((physicalEulerEntropy_convex hg).comp_affineMap affine).le_slope_of_hasDerivAt
    valid0 valid1 zero_lt_one derivative
  simpa only [slope_def_field, Function.comp_apply, endpoint, origin, sub_zero, div_one] using bound

private theorem pairing_scale (w v : State ℝ) (a : ℝ) :
    statePairing w (a • v) = a * statePairing w v := by
  simp only [statePairing, Pi.smul_apply, smul_eq_mul]
  ring

private theorem pairing_sub_right (w u v : State ℝ) :
    statePairing w (u-v) = statePairing w u - statePairing w v := by
  simp only [statePairing, Pi.sub_apply]
  ring

private theorem pairing_sub_left (w u v : State ℝ) :
    statePairing (u-v) w = statePairing u w - statePairing v w := by
  simp only [statePairing, Pi.sub_apply]
  ring

theorem rusanovBar_implies_tadmor {gamma rate : ℝ} (area : Area ℝ) (hg : 1 < gamma)
    (ha : 0 < rate) {l r : State ℝ}
    (hl : l ∈ Blocks.euler2DDomain gamma) (hr : r ∈ Blocks.euler2DDomain gamma)
    (face : RusanovFaceEntropy (Blocks.euler2DDomain gamma) (physicalEulerEntropy gamma)
      (physical gamma area) (eulerEntropyFlux gamma area) rate l r) :
    statePairing (entropyVariables gamma r - entropyVariables gamma l)
      (rusanovTransfer (physical gamma area) rate l r) ≤
      entropyPotential gamma area r - entropyPotential gamma area l := by
  let eta := physicalEulerEntropy gamma
  let flux := physical gamma area
  let q := eulerEntropyFlux gamma area
  let b := rusanovBar flux rate l r
  let f := rusanovTransfer flux rate l r
  let wl := entropyVariables gamma l
  let wr := entropyVariables gamma r
  have bl : rate • (b - l) = flux l - f := rusanovBar_transfer flux ha l r
  have br : rate • (b - r) = f - flux r := by
    funext i
    simp only [b, f, rusanovBar, rusanovTransfer,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [ha.ne']
    ring
  have tl : statePairing wl (b-l) ≤ eta b - eta l := physicalEntropy_tangent hg hl face.1
  have tr : statePairing wr (b-r) ≤ eta b - eta r := physicalEntropy_tangent hg hr face.1
  have bound : (2 * rate) * eta b ≤ rate * (eta l + eta r) - (q r - q l) := by
    calc
      _ ≤ (2 * rate) * ((eta l + eta r) / 2 - (q r - q l) / (2 * rate)) :=
        mul_le_mul_of_nonneg_left face.2 (by positivity)
      _ = _ := by field_simp [ha.ne']
  have sum : rate * (statePairing wl (b-l) + statePairing wr (b-r)) ≤ q l - q r := by
    calc
      _ ≤ rate * ((eta b - eta l) + (eta b - eta r)) :=
        mul_le_mul_of_nonneg_left (add_le_add tl tr) ha.le
      _ = (2 * rate) * eta b - rate * (eta l + eta r) := by ring
      _ ≤ _ := by linarith only [bound]
  rw [mul_add, ← pairing_scale, ← pairing_scale, bl, br, pairing_sub_right, pairing_sub_right] at sum
  change statePairing (wr - wl) f ≤ (statePairing wr (flux r) - q r) -
    (statePairing wl (flux l) - q l)
  rw [pairing_sub_left]
  linarith only [sum]

end CFDLean.Exec.FV.Contracts.EulerBoundary
