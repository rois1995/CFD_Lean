import CFDLean.Entropy.Scalar.Burgers
import CFDLean.Exec.WenoRefinement
import CFDLean.Exec.FV.Contracts.Entropy.HighOrder

/-! Trusted C5 statements use the pre-existing Rusanov balance and execution profile. -/

namespace CFDLean.Verification.C5Challenge

open CFDLean.Burgers CFDLean.Exec CFDLean.Exec.FV1D.Compatibility
open CFDLean.Scalar.FiniteVolume
open scoped BigOperators CFDLean.Exec.E1 CFDLean.Exec.E1.E1M

noncomputable abbrev nextCell (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size) : ℝ :=
  (uniformBurgersFirstOrder dx dt u)[i.val]'(by simp)

noncomputable abbrev eta (a : ℝ) : ℝ := a * a / 2

noncomputable abbrev faceEntropy (u : Array ℝ) (i : Fin u.size) : ℝ :=
  entropyFlux (arrayGrid u.size) entropyVariable entropyPotential Rusanov.numericalFlux
    (fun j => u[j]) i

noncomputable abbrev firstOrderCfl (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size) : Prop :=
  dt / dx * (Rusanov.waveSpeed u[prevIdx i] u[i] + Rusanov.waveSpeed u[i] u[nextIdx i]) ≤ 1 / 3

def FirstOrderCellEntropy : Prop :=
  ∀ (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size), 0 < dx → 0 ≤ dt → firstOrderCfl dx dt u i →
    eta (nextCell dx dt u i) - eta u[i] +
      dt / dx * (faceEntropy u i - faceEntropy u (prevIdx i)) ≤ 0

def FirstOrderTotalEntropy : Prop :=
  ∀ (dx dt : ℝ) (u : Array ℝ), 0 < dx → 0 ≤ dt → (∀ i, firstOrderCfl dx dt u i) →
    dx * (∑ i, eta (nextCell dx dt u i)) ≤ dx * (∑ i : Fin u.size, eta u[i]) ∧
    dx * (∑ i, nextCell dx dt u i) = dx * (∑ i : Fin u.size, u[i])

open CFDLean.Exec.FV1D (TimeIntegrator)

noncomputable abbrev trustedFE {n : Nat} (dx dt : ℝ) (u : Fin n → ℝ) : Fin n → ℝ :=
  Time.ForwardEuler.step dt (rhs (arrayGrid n) dx Rusanov.numericalFlux) u

noncomputable abbrev trustedMiddle {n : Nat} (dx dt : ℝ) (u : Fin n → ℝ) : Fin n → ℝ :=
  (3/4 : ℝ) • u + (1/4 : ℝ) • trustedFE dx dt (trustedFE dx dt u)

noncomputable abbrev gridCfl {n : Nat} (dx dt : ℝ) (u : Fin n → ℝ) (i : Fin n) : Prop :=
  dt / dx * (Rusanov.waveSpeed (u (prevIdx i)) (u i) +
    Rusanov.waveSpeed (u i) (u (nextIdx i))) ≤ 1 / 3

noncomputable def stageCfl {n : Nat} (method : TimeIntegrator) (dx dt : ℝ) (u : Fin n → ℝ)
    (i : Fin n) : Prop :=
  match method with
  | .forwardEuler => gridCfl dx dt u i
  | .ssprk2 => gridCfl dx dt u i ∧ gridCfl dx dt (trustedFE dx dt u) i
  | .ssprk3 => gridCfl dx dt u i ∧ gridCfl dx dt (trustedFE dx dt u) i ∧
    gridCfl dx dt (trustedMiddle dx dt u) i

noncomputable def effectiveFlux {n : Nat} (method : TimeIntegrator) (dx dt : ℝ) (u : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  let q := fun v => entropyFlux (arrayGrid n) entropyVariable entropyPotential Rusanov.numericalFlux v i
  match method with
  | .forwardEuler => q u
  | .ssprk2 => (q u + q (trustedFE dx dt u)) / 2
  | .ssprk3 => (q u + q (trustedFE dx dt u)) / 6 + 2/3 * q (trustedMiddle dx dt u)

noncomputable abbrev scheduleNext (method : TimeIntegrator) (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size) : ℝ :=
  (uniformBurgersSchedule method dx dt u)[i.val]'(by simp)

def SSPCellEntropy (method : TimeIntegrator) : Prop :=
  ∀ (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size), 0 < dx → 0 ≤ dt →
    stageCfl method dx dt (fun j => u[j]) i →
    eta (scheduleNext method dx dt u i) - eta u[i] +
      dt / dx * (effectiveFlux method dx dt (fun j => u[j]) i -
        effectiveFlux method dx dt (fun j => u[j]) (prevIdx i)) ≤ 0

def SSPTotalEntropy : Prop :=
  ∀ (method : TimeIntegrator) (dx dt : ℝ) (u : Array ℝ), 0 < dx → 0 ≤ dt →
    (∀ i, stageCfl method dx dt (fun j => u[j]) i) →
    dx * (∑ i, eta (scheduleNext method dx dt u i)) ≤ dx * (∑ i : Fin u.size, eta u[i]) ∧
    dx * (∑ i, scheduleNext method dx dt u i) = dx * (∑ i : Fin u.size, u[i])


open CFDLean.Exec.FV.Contracts.Entropy

def CandidateFluxEntropy : Prop :=
  ∀ (n : Nat) (dx ratio : ℝ) (u face : Fin n → ℝ), 0 < dx → 0 ≤ ratio →
    ratio * (∑ i, (face i - face (prevIdx i))^2) ≤ 2 * ∑ i, (u i - u (nextIdx i)) * face i →
    dx * (∑ i, eta (u i - ratio * (face i - face (prevIdx i)))) ≤ dx * (∑ i, eta (u i))

def AcceptedStageEntropy : Prop :=
  ∀ (method : Method) (epsilon dx dt : ℝ) (slot : Nat) (u : Array ℝ)
    (out : Array ℝ × StageDecision), checkedHighOrderStage method epsilon dx dt slot u = .ok out →
    out.1.size = u.size ∧ dx * (out.1.map eta).sum ≤ dx * (u.map eta).sum ∧ dx * out.1.sum = dx * u.sum

def AcceptedScheduleEntropy : Prop :=
  ∀ (schedule : TimeIntegrator) (method : Method) (epsilon dx dt : ℝ) (u : Array ℝ)
    (out : CheckedSchedule ℝ StageDecision), checkedHighOrder schedule method epsilon dx dt u = .ok out →
    out.result.size = u.size ∧ dx * (out.result.map eta).sum ≤ dx * (u.map eta).sum ∧
      dx * out.result.sum = dx * u.sum

def asReal (u : Array ℚ) : Array ℝ := u.map fun q : ℚ => (q : ℝ)

def AcceptedRationalStageEntropy : Prop :=
  ∀ (method : Method) (epsilon dx dt : ℚ) (slot : Nat) (u : Array ℚ)
    (out : Array ℚ × StageDecision), checkedHighOrderStage method epsilon dx dt slot u = .ok out →
    out.1.size = u.size ∧ (dx : ℝ) * ((asReal out.1).map eta).sum ≤ (dx : ℝ) * ((asReal u).map eta).sum ∧
      (dx : ℝ) * (asReal out.1).sum = (dx : ℝ) * (asReal u).sum

def AcceptedRationalScheduleEntropy : Prop :=
  ∀ (schedule : TimeIntegrator) (method : Method) (epsilon dx dt : ℚ) (u : Array ℚ)
    (out : CheckedSchedule ℚ StageDecision), checkedHighOrder schedule method epsilon dx dt u = .ok out →
    out.result.size = u.size ∧
      (dx : ℝ) * ((asReal out.result).map eta).sum ≤ (dx : ℝ) * ((asReal u).map eta).sum ∧
      (dx : ℝ) * (asReal out.result).sum = (dx : ℝ) * (asReal u).sum

end CFDLean.Verification.C5Challenge
