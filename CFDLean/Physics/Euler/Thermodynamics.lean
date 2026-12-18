import CFDLean.Physics.Euler.State
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Thermodynamic variables for an ideal gas with gas constant normalized to one. -/

noncomputable section

namespace CFDLean

namespace Primitive

variable {d : ℕ}

def temperature (W : Primitive d) : ℝ := W.pressure / W.density

def soundSpeed (γ : ℝ) (W : Primitive d) : ℝ := Real.sqrt (γ * W.temperature)

def specificEntropy (γ : ℝ) (W : Primitive d) : ℝ :=
  Real.log W.pressure - γ * Real.log W.density

def entropyDensity (γ : ℝ) (W : Primitive d) : ℝ :=
  -W.density * W.specificEntropy γ

theorem temperature_pos {W : Primitive d} (hW : W.Admissible) : 0 < W.temperature :=
  div_pos hW.2 hW.1

theorem soundSpeed_pos {γ : ℝ} (hγ : 1 < γ) {W : Primitive d} (hW : W.Admissible) :
    0 < W.soundSpeed γ :=
  Real.sqrt_pos.mpr (mul_pos (zero_lt_one.trans hγ) (temperature_pos hW))

theorem soundSpeed_eq (γ : ℝ) (W : Primitive d) :
    W.soundSpeed γ = Real.sqrt (γ * W.pressure / W.density) := by
  rw [soundSpeed, temperature, mul_div_assoc]

end Primitive

namespace Conservative

def normalMomentum (U : Conservative 2) (n : Vector 2) : ℝ :=
  U.momentum 0 * n 0 + U.momentum 1 * n 1

def tangentialMomentum (U : Conservative 2) (n : Vector 2) : ℝ :=
  U.momentum 1 * n 0 - U.momentum 0 * n 1

/-- The normal problem retains the full internal energy by removing tangential kinetic energy. -/
def normalProjection (U : Conservative 2) (n : Vector 2) : Conservative 1 :=
  ⟨U.density, fun _ => U.normalMomentum n,
    U.energy - U.tangentialMomentum n ^ 2 / (2 * U.density)⟩

private theorem momentum_norm (U : Conservative 2) (n : Vector 2) (hn : squareSum n = 1) :
    U.normalMomentum n ^ 2 + U.tangentialMomentum n ^ 2 = squareSum U.momentum := by
  calc
    _ = squareSum U.momentum * squareSum n := by
      simp only [normalMomentum, tangentialMomentum, squareSum, Fin.sum_univ_two]
      ring
    _ = _ := by rw [hn, mul_one]

theorem normalProjection_pressure (γ : ℝ) (U : Conservative 2) (n : Vector 2)
    (hn : squareSum n = 1) : (U.normalProjection n).pressure γ = U.pressure γ := by
  simp only [pressure, normalProjection, squareSum, Fin.sum_univ_one]
  rw [sub_sub, ← add_div, add_comm (U.tangentialMomentum n ^ 2), momentum_norm U n hn]
  rfl

theorem normalProjection_admissible (γ : ℝ) (U : Conservative 2) (n : Vector 2)
    (hn : squareSum n = 1) : (U.normalProjection n).Admissible γ ↔ U.Admissible γ := by
  unfold Admissible
  rw [normalProjection_pressure γ U n hn]
  rfl

theorem normalProjection_temperature (γ : ℝ) (U : Conservative 2) (n : Vector 2)
    (hn : squareSum n = 1) : ((U.normalProjection n).toPrimitive γ).temperature =
      (U.toPrimitive γ).temperature := by
  change (U.normalProjection n).pressure γ / U.density = U.pressure γ / U.density
  rw [normalProjection_pressure γ U n hn]

theorem normalProjection_soundSpeed (γ : ℝ) (U : Conservative 2) (n : Vector 2)
    (hn : squareSum n = 1) : ((U.normalProjection n).toPrimitive γ).soundSpeed γ =
      (U.toPrimitive γ).soundSpeed γ := by
  simp only [Primitive.soundSpeed, normalProjection_temperature γ U n hn]

end Conservative

end CFDLean
