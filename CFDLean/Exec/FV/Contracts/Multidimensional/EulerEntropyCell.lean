import CFDLean.Exec.FV.Contracts.Multidimensional.EulerEntropy
import CFDLean.Discrete.FixedMesh
import Mathlib.Analysis.Convex.Jensen

/-! Conditional Rusanov entropy balance in the outward orientation of each cell. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open scoped BigOperators

variable {k : Nat}
local notation "State" => Fin k → ℝ

def rusanovBar (physical : State → State) (rate : ℝ) (left right : State) : State :=
  (1 / 2 : ℝ) • (left + right) - (1 / (2 * rate)) • (physical right - physical left)

def rusanovTransfer (physical : State → State) (rate : ℝ) (left right : State) : State :=
  (1 / 2 : ℝ) • (physical left + physical right) - (rate / 2) • (right - left)

def rusanovEntropyFlux (entropy normalFlux : State → ℝ) (rate : ℝ) (left right : State) : ℝ :=
  (normalFlux left + normalFlux right) / 2 - rate / 2 * (entropy right - entropy left)

/-- The bars and physical entropy fluxes are stated in the actual Rusanov orientation. -/
def RusanovFaceEntropy (domain : Set State) (entropy : State → ℝ) (physical : State → State)
    (normalFlux : State → ℝ) (rate : ℝ) (left right : State) : Prop :=
  rusanovBar physical rate left right ∈ domain ∧
  entropy (rusanovBar physical rate left right) ≤
    (entropy left + entropy right) / 2 - (normalFlux right - normalFlux left) / (2 * rate)

theorem rusanovBar_transfer (physical : State → State) {rate : ℝ} (positive : 0 < rate)
    (left right : State) :
    rate • (rusanovBar physical rate left right - left) = physical left - rusanovTransfer physical rate left right := by
  funext k
  simp only [rusanovBar, rusanovTransfer, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  field_simp [positive.ne']
  ring

theorem rusanovBar_entropyFlux (entropy normalFlux : State → ℝ) {rate : ℝ} (positive : 0 < rate)
    (left right : State) :
    rate * ((entropy left + entropy right) / 2 - (normalFlux right - normalFlux left) / (2 * rate) - entropy left) =
      normalFlux left - rusanovEntropyFlux entropy normalFlux rate left right := by
  unfold rusanovEntropyFlux
  field_simp [positive.ne']
  ring

theorem rusanovTransfer_reverse (physical : State → State) (rate : ℝ) (left right : State) :
    rusanovTransfer (fun u => -physical u) rate right left = -rusanovTransfer physical rate left right := by
  funext k
  simp only [rusanovTransfer, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem rusanovBar_reverse (physical : State → State) (rate : ℝ) (left right : State) :
    rusanovBar (fun u => -physical u) rate right left = rusanovBar physical rate left right := by
  funext k
  simp only [rusanovBar, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem rusanovFaceEntropy_reverse {domain : Set State} {entropy : State → ℝ} {physical : State → State}
    {normalFlux : State → ℝ} {rate : ℝ} {left right : State}
    (h : RusanovFaceEntropy domain entropy physical normalFlux rate left right) :
    RusanovFaceEntropy domain entropy (fun u => -physical u) (fun u => -normalFlux u) rate right left := by
  unfold RusanovFaceEntropy at *
  rw [rusanovBar_reverse]
  convert h using 2
  ring

theorem rusanovEntropyFlux_reverse (entropy normalFlux : State → ℝ) (rate : ℝ) (left right : State) :
    rusanovEntropyFlux entropy (fun u => -normalFlux u) rate right left =
      -rusanovEntropyFlux entropy normalFlux rate left right := by
  unfold rusanovEntropyFlux
  ring

variable {I : Type*} [Fintype I]

/-- Every entry is one outward incidence, with its own face length and wave speed. -/
structure EulerCellFaces (I : Type*) (dimension : Nat) where
  length : I → ℝ
  rate : I → ℝ
  neighbor : I → (Fin dimension → ℝ)
  physical : I → (Fin dimension → ℝ) → (Fin dimension → ℝ)
  normalFlux : I → (Fin dimension → ℝ) → ℝ

variable (f : EulerCellFaces I k)

def EulerCellFaces.weight (factor : ℝ) (i : I) : ℝ := factor * f.length i * f.rate i

def EulerCellFaces.advance (factor : ℝ) (u : State) : State :=
  u - factor • ∑ i, f.length i • rusanovTransfer (f.physical i) (f.rate i) u (f.neighbor i)

/-- The Euler update equals the convex combination of the occupied cell and all its bars. -/
theorem EulerCellFaces.advance_eq_bars (factor : ℝ) (u : State)
    (positive : ∀ i, 0 < f.rate i) (closure : ∑ i, f.length i • f.physical i u = 0) :
    f.advance factor u = (1 - ∑ i, f.weight factor i) • u +
      ∑ i, f.weight factor i • rusanovBar (f.physical i) (f.rate i) u (f.neighbor i) := by
  funext j
  have closed := congrFun closure j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at closed
  have residual (i : I) :=
    congrFun (rusanovBar_transfer (f.physical i) (positive i) u (f.neighbor i)) j
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at residual
  have sums := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    congrArg (fun x : ℝ => factor * f.length i * x) (residual i)
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc] at sums
  simp only [EulerCellFaces.advance, EulerCellFaces.weight, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sub_mul, Finset.sum_mul]
  have zero : ∑ i, factor * f.length i * f.physical i u j = 0 := by
    simp only [mul_assoc, ← Finset.mul_sum, closed, mul_zero]
  rw [zero] at sums
  simp only [mul_assoc, ← Finset.mul_sum] at sums ⊢
  linarith only [sums]

/-- Metric closure cancels the centre's own physical terms, leaving the numerical entropy flux. -/
theorem EulerCellFaces.advance_entropy (factor : ℝ) (u : State) {domain : Set State} {entropy : State → ℝ}
    (convex : ConvexOn ℝ domain entropy) (mean : u ∈ domain) (time : 0 ≤ factor)
    (lengths : ∀ i, 0 ≤ f.length i) (speeds : ∀ i, 0 < f.rate i)
    (cfl : ∑ i, f.weight factor i ≤ 1) (closure : ∑ i, f.length i • f.physical i u = 0)
    (entropyClosure : ∑ i, f.length i * f.normalFlux i u = 0)
    (faces : ∀ i, RusanovFaceEntropy domain entropy (f.physical i) (f.normalFlux i) (f.rate i) u (f.neighbor i)) :
    f.advance factor u ∈ domain ∧ entropy (f.advance factor u) ≤ entropy u -
      factor * ∑ i, f.length i * rusanovEntropyFlux entropy (f.normalFlux i) (f.rate i) u (f.neighbor i) := by
  rw [f.advance_eq_bars factor u speeds closure]
  have weights (i : I) : 0 ≤ f.weight factor i :=
    mul_nonneg (mul_nonneg time (lengths i)) (speeds i).le
  have total : (1 - ∑ i, f.weight factor i) + ∑ i, f.weight factor i = 1 := by ring
  have stay : 0 ≤ 1 - ∑ i, f.weight factor i := sub_nonneg.mpr cfl
  constructor
  · let weight (i : Option I) := Option.elim i (1 - ∑ j, f.weight factor j) (f.weight factor)
    let given (i : Option I) := Option.elim i u (fun j => rusanovBar (f.physical j) (f.rate j) u (f.neighbor j))
    have state : (∑ i ∈ Finset.insertNone (Finset.univ : Finset I), weight i • given i) ∈ domain :=
      convex.1.sum_mem (Finset.forall_mem_insertNone.2 ⟨stay, fun i _ => weights i⟩) (by simp [weight])
        (Finset.forall_mem_insertNone.2 ⟨mean, fun i _ => (faces i).1⟩)
    simpa [weight, given] using state
  · apply (convex.map_add_sum_le (fun i _ => weights i) total (fun i _ => (faces i).1) stay mean).trans
    simp only [smul_eq_mul]
    have bound (i : I) :
        f.weight factor i * entropy (rusanovBar (f.physical i) (f.rate i) u (f.neighbor i)) ≤
          f.weight factor i * entropy u + factor * f.length i * (f.normalFlux i u -
            rusanovEntropyFlux entropy (f.normalFlux i) (f.rate i) u (f.neighbor i)) := by
      have h := mul_le_mul_of_nonneg_left (faces i).2 (weights i)
      have equality := congrArg (fun x : ℝ => factor * f.length i * x)
        (rusanovBar_entropyFlux entropy (f.normalFlux i) (speeds i) u (f.neighbor i))
      unfold EulerCellFaces.weight at h ⊢
      simp only [mul_sub, ← mul_assoc] at equality
      linarith only [h, equality]
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i
    simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
    have zero : ∑ i, factor * f.length i * f.normalFlux i u = 0 := by
      simp only [mul_assoc, ← Finset.mul_sum, entropyClosure, mul_zero]
    rw [zero, ← Finset.sum_mul] at h
    simp only [mul_assoc, ← Finset.mul_sum] at h
    linarith only [h]

end CFDLean.Exec.FV.Contracts.Multidimensional
