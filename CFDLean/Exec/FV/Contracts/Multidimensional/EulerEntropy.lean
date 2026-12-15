import CFDLean.Exec.FV.Contracts.Blocks.Instances.Euler2D
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Convex physical entropy of the conserved Euler state, in the native component order. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.FV1D
open Mesh2D.Euler (State state)
open FV.Contracts.Blocks (euler2DDomain euler2DInternalEnergy)
open Real (log)

def physicalEulerEntropy (gamma : ℝ) (u : State ℝ) : ℝ :=
  -(u 0) * (log (Mesh2D.Euler.pressure gamma u) - gamma * log (u 0))

def eulerEntropyFlux (gamma : ℝ) (normal : Mesh2D.Area ℝ) (u : State ℝ) : ℝ :=
  physicalEulerEntropy gamma u * (Mesh2D.Euler.normalMomentum u normal / u 0)

private theorem entropy_perspective {gamma : ℝ} (hg : 1 < gamma) {u : State ℝ}
    (hu : u ∈ euler2DDomain gamma) :
    physicalEulerEntropy gamma u =
      -(u 0) * log (euler2DInternalEnergy u / u 0) +
        (gamma - 1) * (u 0 * log (u 0)) - u 0 * log (gamma - 1) := by
  have energy := Blocks.euler2D_internalEnergy_pos hg hu
  rw [physicalEulerEntropy, Blocks.euler2D_pressure_eq_internalEnergy,
    Real.log_mul (sub_pos.mpr hg).ne' energy.ne', Real.log_div energy.ne' hu.1.ne']
  ring

/-- The weights in logarithmic Jensen are proportional to each weighted density. -/
theorem physicalEulerEntropy_convex {gamma : ℝ} (hg : 1 < gamma) :
    ConvexOn ℝ (euler2DDomain gamma) (physicalEulerEntropy gamma) := by
  refine ⟨Blocks.euler2D_domain_convex gamma hg, ?_⟩
  intro u hu v hv a b ha hb total
  let w := a • u + b • v
  have hw : w ∈ euler2DDomain gamma := Blocks.euler2D_domain_convex gamma hg hu hv ha hb total
  have rho : w 0 = a * u 0 + b * v 0 := rfl
  have huRho : 0 < u 0 := hu.1
  have hvRho : 0 < v 0 := hv.1
  have hwRho : 0 < w 0 := hw.1
  let weightU := a * u 0 / w 0
  let weightV := b * v 0 / w 0
  have weightSum : weightU + weightV = 1 := by
    dsimp only [weightU, weightV]
    rw [← add_div, ← rho, div_self hwRho.ne']
  have eu := Blocks.euler2D_internalEnergy_pos hg hu
  have ev := Blocks.euler2D_internalEnergy_pos hg hv
  have ew := Blocks.euler2D_internalEnergy_pos hg hw
  have avg : weightU * (euler2DInternalEnergy u / u 0) + weightV * (euler2DInternalEnergy v / v 0) =
      (a * euler2DInternalEnergy u + b * euler2DInternalEnergy v) / w 0 := by
    dsimp only [weightU, weightV]
    field_simp [huRho.ne', hvRho.ne', hwRho.ne']
  have jensen := strictConcaveOn_log_Ioi.concaveOn.2
    (show euler2DInternalEnergy u / u 0 ∈ Set.Ioi (0 : ℝ) from div_pos eu huRho)
    (show euler2DInternalEnergy v / v 0 ∈ Set.Ioi (0 : ℝ) from div_pos ev hvRho)
    (show 0 ≤ weightU from div_nonneg (mul_nonneg ha huRho.le) hwRho.le)
    (show 0 ≤ weightV from div_nonneg (mul_nonneg hb hvRho.le) hwRho.le) weightSum
  simp only [smul_eq_mul] at jensen
  rw [avg] at jensen
  have energy : a * euler2DInternalEnergy u + b * euler2DInternalEnergy v ≤ euler2DInternalEnergy w :=
    (Blocks.euler2D_internalEnergy_concave gamma hg).2 hu hv ha hb total
  have avgPositive : 0 < a * euler2DInternalEnergy u + b * euler2DInternalEnergy v := by
    rcases ha.eq_or_lt with h | h
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha eu.le) (mul_pos hb' ev)
    · exact add_pos_of_pos_of_nonneg (mul_pos h eu) (mul_nonneg hb ev.le)
  have bound := Real.log_le_log (div_pos avgPositive hwRho) (div_le_div_of_nonneg_right energy hwRho.le)
  have perspective :
      -(w 0) * log (euler2DInternalEnergy w / w 0) ≤
        a * (-(u 0) * log (euler2DInternalEnergy u / u 0)) +
          b * (-(v 0) * log (euler2DInternalEnergy v / v 0)) := by
    have coefficients :
        w 0 * (weightU * log (euler2DInternalEnergy u / u 0) +
          weightV * log (euler2DInternalEnergy v / v 0)) =
        a * u 0 * log (euler2DInternalEnergy u / u 0) +
          b * v 0 * log (euler2DInternalEnergy v / v 0) := by
      dsimp only [weightU, weightV]
      field_simp [hwRho.ne']
    have h := mul_le_mul_of_nonneg_left (jensen.trans bound) hwRho.le
    rw [coefficients] at h
    linarith only [h]
  have density := Real.convexOn_mul_log.2
    (show u 0 ∈ Set.Ici (0 : ℝ) from huRho.le) (show v 0 ∈ Set.Ici (0 : ℝ) from hvRho.le) ha hb total
  simp only [smul_eq_mul, ← rho] at density
  have density := mul_le_mul_of_nonneg_left density (sub_pos.mpr hg).le
  change physicalEulerEntropy gamma w ≤
    a * physicalEulerEntropy gamma u + b * physicalEulerEntropy gamma v
  rw [entropy_perspective hg hw, entropy_perspective hg hu, entropy_perspective hg hv]
  rw [rho]
  rw [rho] at perspective density
  nlinarith only [perspective, density]

/-- Insert the zero transverse momentum used by the line route. -/
def embedEulerLine : EulerState ℝ →ₗ[ℝ] State ℝ where
  toFun u := state (u 0) (u 1) 0 (u 2)
  map_add' u v := by
    funext k
    fin_cases k <;> first | rfl | exact (zero_add 0).symm
  map_smul' a u := by
    funext k
    fin_cases k <;> first | rfl | exact (mul_zero a).symm

theorem embedEulerLine_pressure (gamma : ℝ) (u : EulerState ℝ) :
    Mesh2D.Euler.pressure gamma (embedEulerLine u) = pressure 1 2 gamma u := by
  change (gamma - 1) * (u 2 - (u 1*u 1 + 0*0)/(2*u 0)) = _
  rw [mul_zero, add_zero]
  rfl

@[simp] theorem embedEulerLine_density (u : EulerState ℝ) : embedEulerLine u 0 = u 0 := rfl

theorem physicalEulerLineEntropy_convex {gamma : ℝ} (hg : 1 < gamma) :
    ConvexOn ℝ {u : EulerState ℝ | 0 < u 0 ∧ 0 < pressure 1 2 gamma u}
      (fun u => -(u 0) * (log (pressure 1 2 gamma u) - gamma * log (u 0))) := by
  have exact := (physicalEulerEntropy_convex hg).comp_linearMap embedEulerLine
  have entropy : physicalEulerEntropy gamma ∘ embedEulerLine =
      fun u => -(u 0) * (log (pressure 1 2 gamma u) - gamma * log (u 0)) := by
    funext u
    simp only [Function.comp_apply, physicalEulerEntropy, embedEulerLine_density, embedEulerLine_pressure]
  simpa only [euler2DDomain, Set.preimage_ofPred_eq, embedEulerLine_pressure, embedEulerLine_density,
    entropy] using exact

end CFDLean.Exec.FV.Contracts.Multidimensional
