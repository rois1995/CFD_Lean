import CFDLean.Exec.FV.Contracts.EulerFace.Thermodynamics
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerEntropyCell
import CFDLean.Schemes.Boundary.Stationary

/-! Integrated wall transfers in the conserved Euler coordinates. -/

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Mesh2D (Area)
open Mesh2D.Euler (State state pressure normalMomentum physical)
open Multidimensional (physicalEulerEntropy eulerEntropyFlux rusanovTransfer)

inductive WallRealization where
  | pressure
  | reflectedRusanov
  deriving DecidableEq, Repr

inductive Policy where
  | slipWall (realization : WallRealization)
  | symmetry
  | openBoundary
  | farField
  | copyOwner
  deriving DecidableEq, Repr

section Transfer
variable {α : Type}

def areaSquare [Mul α] [Add α] (area : Area α) : α :=
  area.1 * area.1 + area.2 * area.2

def pressureWall [Zero α] [Mul α] (p : α) (area : Area α) : State α :=
  state 0 (p * area.1) (p * area.2) 0

def reflectedPressure [Add α] [Sub α] [Mul α] [Div α] [OfNat α 1] [OfNat α 2]
    (gamma : α) (area : Area α) (coefficient : α) (u : State α) : α :=
  let q := normalMomentum u area / u 0
  pressure gamma u + u 0 * ((q * q + coefficient * q) / areaSquare area)

def reflectedWall [Zero α] [Add α] [Sub α] [Mul α] [Div α] [OfNat α 1] [OfNat α 2]
    (gamma : α) (area : Area α) (coefficient : α) (u : State α) : State α :=
  pressureWall (reflectedPressure gamma area coefficient u) area

theorem pressureWall_components [Zero α] [Mul α] (p : α) (area : Area α) :
    pressureWall p area 0 = 0 ∧ pressureWall p area 1 = p * area.1 ∧
      pressureWall p area 2 = p * area.2 ∧ pressureWall p area 3 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Transfer

private theorem state_zero {α : Type} (a b c d : α) : state a b c d 0 = a := rfl
private theorem state_one {α : Type} (a b c d : α) : state a b c d 1 = b := rfl
private theorem state_two {α : Type} (a b c d : α) : state a b c d 2 = c := rfl
private theorem state_three {α : Type} (a b c d : α) : state a b c d 3 = d := rfl

noncomputable def reflectedState (area : Area ℝ) (u : State ℝ) : State ℝ :=
  let q := 2 * normalMomentum u area / areaSquare area
  state (u 0) (u 1 - q * area.1) (u 2 - q * area.2) (u 3)

private theorem reflect_normal (area : Area ℝ) (u : State ℝ) (hA : areaSquare area ≠ 0) :
    normalMomentum (reflectedState area u) area = -normalMomentum u area := by
  let m := normalMomentum u area
  let d := areaSquare area
  change (u 1 - (2*m/d) * area.1) * area.1 + (u 2 - (2*m/d) * area.2) * area.2 = -m
  calc
    _ = m - (2*m/d)*d := by dsimp [m, d, normalMomentum, areaSquare]; ring
    _ = -m := by rw [div_mul_cancel₀ _ (show d ≠ 0 from hA)]; ring

private theorem reflect_pressure (gamma : ℝ) (area : Area ℝ) (u : State ℝ)
    (hA : areaSquare area ≠ 0) :
    pressure gamma (reflectedState area u) = pressure gamma u := by
  let q := 2 * normalMomentum u area / areaSquare area
  have squared : (u 1 - q * area.1) * (u 1 - q * area.1) +
      (u 2 - q * area.2) * (u 2 - q * area.2) = u 1 * u 1 + u 2 * u 2 := by
    calc
      _ = u 1 * u 1 + u 2 * u 2 +
          q * (q * areaSquare area - 2 * normalMomentum u area) := by
        unfold areaSquare normalMomentum
        ring
      _ = _ := by
        have hq : q * areaSquare area = 2 * normalMomentum u area := div_mul_cancel₀ _ hA
        rw [hq]
        ring

  change (gamma - 1) * (u 3 - ((u 1 - q * area.1) * (u 1 - q * area.1) +
    (u 2 - q * area.2) * (u 2 - q * area.2)) / (2 * u 0)) = pressure gamma u
  rw [squared]
  rfl

theorem reflectedState_involutive (area : Area ℝ) (u : State ℝ)
    (hA : areaSquare area ≠ 0) : reflectedState area (reflectedState area u) = u := by
  let ghost := reflectedState area u
  change state (ghost 0)
    (ghost 1 - (2 * normalMomentum ghost area / areaSquare area) * area.1)
    (ghost 2 - (2 * normalMomentum ghost area / areaSquare area) * area.2) (ghost 3) = u
  rw [show normalMomentum ghost area = -normalMomentum u area from reflect_normal _ _ hA]
  funext k
  fin_cases k
  · rfl
  · change (u 1 - (2 * normalMomentum u area / areaSquare area)*area.1) -
      (2 * (-normalMomentum u area) / areaSquare area)*area.1 = u 1
    ring
  · change (u 2 - (2 * normalMomentum u area / areaSquare area)*area.2) -
      (2 * (-normalMomentum u area) / areaSquare area)*area.2 = u 2
    ring
  · rfl

theorem pressureWall_agrees_M4 (p : ℝ) (area : Area ℝ) :
    let traction := CFDLean.Boundary.pressureTransfer p ![area.1, area.2, 0]
    pressureWall p area = state (traction 0) (traction 1) (traction 2) (traction 4) := rfl

theorem pressureWall_reverse (p : ℝ) (area : Area ℝ) :
    pressureWall p (-area.1, -area.2) = -pressureWall p area := by
  funext k
  fin_cases k
  · exact (neg_zero : -(0 : ℝ) = 0).symm
  · exact mul_neg _ _
  · exact mul_neg _ _
  · exact (neg_zero : -(0 : ℝ) = 0).symm

theorem pressureWall_eq_physical (gamma : ℝ) (area : Area ℝ) (u : State ℝ)
    (tangent : normalMomentum u area = 0) :
    pressureWall (pressure gamma u) area = physical gamma area u := by
  unfold physical
  rw [tangent]
  simp only [zero_div, mul_zero, zero_add]
  rfl

theorem reflectedEndpoint_eq_owner (gamma : ℝ) (area : Area ℝ) (u : State ℝ)
    (hA : areaSquare area ≠ 0) :
    Mesh2D.Euler.waveSpeed gamma abs Real.sqrt max area u (reflectedState area u) =
      Mesh2D.Euler.waveSpeed gamma abs Real.sqrt max area u u := by
  have sameDensity : reflectedState area u 0 = u 0 := rfl
  simp only [Mesh2D.Euler.waveSpeed]
  rw [reflect_normal _ _ hA, reflect_pressure _ _ _ hA, sameDensity, neg_div, abs_neg]

theorem reflectedWall_eq_rusanov (gamma : ℝ) (area : Area ℝ) (coefficient : ℝ) (u : State ℝ)
    (hA : areaSquare area ≠ 0) (hρ : u 0 ≠ 0) :
    reflectedWall gamma area coefficient u =
      rusanovTransfer (physical gamma area) coefficient u (reflectedState area u) := by
  let m := normalMomentum u area
  let q := m / u 0
  let d := areaSquare area
  let k := 2 * m / d
  let p := pressure gamma u
  have output :
      physical gamma area (reflectedState area u) =
      state (-m) ((u 1 - k * area.1) * (-q) + p * area.1)
        ((u 2 - k * area.2) * (-q) + p * area.2) ((u 3 + p) * (-q)) := by
    simp only [physical]
    rw [reflect_normal _ _ hA, reflect_pressure _ _ _ hA, neg_div]
    rfl
  unfold rusanovTransfer
  rw [output]
  funext i
  fin_cases i
  · change 0 = (1 / 2 : ℝ) * (m + -m) - (coefficient / 2) * (u 0 - u 0)
    ring
  · change (p + u 0 * ((q*q + coefficient*q)/d)) * area.1 =
      (1 / 2 : ℝ) * (u 1*q + p*area.1 + ((u 1-k*area.1)*(-q) + p*area.1)) -
        (coefficient/2) * ((u 1-k*area.1)-u 1)
    dsimp only [q, k]
    field_simp [hρ, show d ≠ 0 from hA]
    ring
  · change (p + u 0 * ((q*q + coefficient*q)/d)) * area.2 =
      (1 / 2 : ℝ) * (u 2*q + p*area.2 + ((u 2-k*area.2)*(-q) + p*area.2)) -
        (coefficient/2) * ((u 2-k*area.2)-u 2)
    dsimp only [q, k]
    field_simp [hρ, show d ≠ 0 from hA]
    ring
  · change 0 = (1 / 2 : ℝ) * ((u 3 + p) * q + (u 3 + p) * (-q)) -
      (coefficient / 2) * (u 3 - u 3)
    ring

noncomputable def entropyVariables (gamma : ℝ) (u : State ℝ) : State ℝ :=
  let rho := u 0
  let p := pressure gamma u
  let s := Real.log p - gamma * Real.log rho
  let factor := (gamma - 1) / p
  state (gamma - s - factor * ((u 1 * u 1 + u 2 * u 2) / (2 * rho)))
    (factor * u 1) (factor * u 2) (-(factor * rho))

def statePairing (w u : State ℝ) : ℝ := w 0 * u 0 + w 1 * u 1 + w 2 * u 2 + w 3 * u 3

noncomputable def entropyPotential (gamma : ℝ) (area : Area ℝ) (u : State ℝ) : ℝ :=
  statePairing (entropyVariables gamma u) (physical gamma area u) -
    eulerEntropyFlux gamma area u

theorem entropyPotential_eq (gamma : ℝ) (area : Area ℝ) (u : State ℝ)
    (rho : u 0 ≠ 0) (p : pressure gamma u ≠ 0) :
    entropyPotential gamma area u = (gamma - 1) * normalMomentum u area := by
  unfold entropyPotential statePairing entropyVariables eulerEntropyFlux
    physicalEulerEntropy physical normalMomentum
  change _ = (gamma - 1) * (u 1 * area.1 + u 2 * area.2)
  simp only [state_zero, state_one, state_two, state_three]
  have pressureDef : pressure gamma u = (gamma - 1) *
      (u 3 - (u 1*u 1 + u 2*u 2)/(2*u 0)) := rfl
  field_simp [rho, p]
  rw [pressureDef]
  field_simp [rho]
  ring

theorem wall_entropyPotential (gamma : ℝ) (area : Area ℝ) (u : State ℝ) (wallPressure : ℝ)
    (rho : u 0 ≠ 0) (p : pressure gamma u ≠ 0) :
    statePairing (entropyVariables gamma u) (pressureWall wallPressure area) -
      entropyPotential gamma area u =
      (gamma - 1) * normalMomentum u area * (wallPressure / pressure gamma u - 1) := by
  rw [entropyPotential_eq _ _ _ rho p]
  unfold statePairing entropyVariables pressureWall normalMomentum
  simp only [state_zero, state_one, state_two, state_three]
  ring

theorem reflectedWall_entropy_nonnegative (gamma : ℝ) (area : Area ℝ) (u : State ℝ)
    (coefficient : ℝ) (hg : 1 < gamma) (hr : 0 < u 0) (hp : 0 < pressure gamma u)
    (ha : 0 < areaSquare area) (hv : |normalMomentum u area / u 0| ≤ coefficient) :
    0 ≤ statePairing (entropyVariables gamma u) (reflectedWall gamma area coefficient u) -
      entropyPotential gamma area u := by
  rw [reflectedWall, wall_entropyPotential _ _ _ _ hr.ne' hp.ne']
  let q := normalMomentum u area / u 0
  have hm : normalMomentum u area = u 0 * q := by
    dsimp only [q]
    field_simp [hr.ne']
  have hq : 0 ≤ q + coefficient := by
    have := (neg_le_abs q).trans hv
    linarith
  have hform : (gamma - 1) * normalMomentum u area *
      (reflectedPressure gamma area coefficient u / pressure gamma u - 1) =
      ((gamma - 1) * (u 0)^2 * q^2 * (q + coefficient)) /
        (pressure gamma u * areaSquare area) := by
    change (gamma - 1) * normalMomentum u area *
      ((pressure gamma u + u 0*((q*q + coefficient*q)/areaSquare area))/pressure gamma u - 1) = _
    rw [hm]
    field_simp [hp.ne', ha.ne']
    ring
  rw [hform]
  positivity

end CFDLean.Exec.FV.Contracts.EulerBoundary
