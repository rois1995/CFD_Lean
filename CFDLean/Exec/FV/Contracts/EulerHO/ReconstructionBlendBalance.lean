import CFDLean.Exec.FV.Contracts.EulerHO.BlendBalance
import CFDLean.Exec.FV.Contracts.EulerBoundary.StageComposition

/-! Reconstruction allowances and signed entropy balance for transfer limiting. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.EulerHO

open EulerBoundary (entropyVariables statePairing)
open Multidimensional (physicalEulerEntropy physicalEulerEntropy_convex)
open scoped BigOperators

variable {N : Type*} [Fintype N]

def reconstructionAllowance (gamma : ℝ) (mean : Fin 4 → ℝ)
    (weight : N → ℝ) (node : N → Fin 4 → ℝ) : ℝ :=
  ∑ j, weight j * (physicalEulerEntropy gamma (node j) - physicalEulerEntropy gamma mean -
    statePairing (entropyVariables gamma mean) (node j - mean))

theorem reconstructionAllowance_nonneg {gamma : ℝ} (hg : 1 < gamma)
    {mean : Fin 4 → ℝ} {weight : N → ℝ} {node : N → Fin 4 → ℝ}
    (hm : mean ∈ Blocks.euler2DDomain gamma)
    (hn : ∀ j, node j ∈ Blocks.euler2DDomain gamma)
    (hw : ∀ j, 0 ≤ weight j) : 0 ≤ reconstructionAllowance gamma mean weight node :=
  Finset.sum_nonneg fun j _ => mul_nonneg
    (hw j) (sub_nonneg.mpr (EulerBoundary.physicalEntropy_tangent hg hm (hn j)))

theorem reconstructionAllowance_constant (gamma : ℝ) (mean : Fin 4 → ℝ)
    (weight : N → ℝ) :
    reconstructionAllowance gamma mean weight (fun _ => mean) = 0 := by
  simp [reconstructionAllowance, statePairing]

theorem reconstructionAllowance_eq_gap_sub_moment (gamma : ℝ) (mean : Fin 4 → ℝ)
    (weight : N → ℝ) (node : N → Fin 4 → ℝ) (normalized : ∑ j, weight j = 1) :
    reconstructionAllowance gamma mean weight node =
      (∑ j, weight j * physicalEulerEntropy gamma (node j)) - physicalEulerEntropy gamma mean -
        statePairing (entropyVariables gamma mean) (∑ j, weight j • node j - mean) := by
  simp only [reconstructionAllowance, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    normalized, one_mul]
  congr 1
  let v := entropyVariables gamma mean
  have pair (j : N) : weight j * statePairing v (node j - mean) =
      statePairing v (weight j • node j - weight j • mean) := by
    simp only [statePairing, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change (∑ j, weight j * statePairing v (node j - mean)) =
    statePairing v ((∑ j, weight j • node j) - mean)
  simp_rw [pair]
  simp only [statePairing, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, normalized, one_mul]

/-- The state and signed entropy charge of a joint exact-real trial are affine.
The budget set uses the one allowance fixed before either trial. -/
theorem reconstructionBlend_convex_trial {gamma a b : ℝ} (hg : 1 < gamma)
    {left right : Fin 4 → ℝ} (hl : left ∈ Blocks.euler2DDomain gamma)
    (hr : right ∈ Blocks.euler2DDomain gamma)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = 1)
    {chargeLeft chargeRight ceiling : ℝ}
    (leftBudget : physicalEulerEntropy gamma left + chargeLeft ≤ ceiling)
    (rightBudget : physicalEulerEntropy gamma right + chargeRight ≤ ceiling) :
    a • left + b • right ∈ Blocks.euler2DDomain gamma ∧
      physicalEulerEntropy gamma (a • left + b • right) + (a * chargeLeft + b * chargeRight) ≤
        ceiling := by
  let convex := physicalEulerEntropy_convex hg
  refine ⟨convex.1 hl hr ha hb sum, ?_⟩
  have bound := convex.2 hl hr ha hb sum
  change _ ≤ a * physicalEulerEntropy gamma left + b * physicalEulerEntropy gamma right at bound
  have l := mul_le_mul_of_nonneg_left leftBudget ha
  have r := mul_le_mul_of_nonneg_left rightBudget hb
  have total : a * ceiling + b * ceiling = ceiling := by rw [← add_mul, sum, one_mul]
  linarith only [bound, l, r, total]

theorem reconstructionBlend_signed_budget {C I B : Type*} [DecidableEq C] [Fintype C]
    [Fintype I] [Fintype B] (mesh : Assembly.Interfaces C I B)
    (volume : C → ℝ) (positive : ∀ i, 0 < volume i) (dt gamma : ℝ)
    (start next : C → Fin 4 → ℝ) (inside : I → ℝ) (outside : B → ℝ) (allowance : C → ℝ)
    (budget : ∀ i, physicalEulerEntropy gamma (next i) - physicalEulerEntropy gamma (start i) +
      (dt / volume i) * FixedMesh.residual mesh inside outside i ≤ allowance i) :
    (∑ i, volume i * physicalEulerEntropy gamma (next i)) -
      (∑ i, volume i * physicalEulerEntropy gamma (start i)) + dt * (∑ f, outside f) ≤
        ∑ i, volume i * allowance i := by
  have item i := mul_le_mul_of_nonneg_left (budget i) (positive i).le
  have divide i : volume i * (dt / volume i) = dt := by field_simp [(positive i).ne']
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => item i
  simp only [mul_add, mul_sub, ← mul_assoc, divide, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, FixedMesh.global_balance] at total
  exact total

theorem reconstructionBlend_ssprk2 {gamma dt : ℝ} {n ni nb : Nat}
    (mesh : Mesh2D.Mesh ℝ n ni nb) (hg : 1 < gamma) (positive : ∀ i : Fin n, 0 < mesh.volume[i])
    {u first second : Mesh2D.Values (Fin 4 → ℝ) n}
    (hu : ∀ i : Fin n, u[i] ∈ Blocks.euler2DDomain gamma)
    (hs : ∀ i : Fin n, second[i] ∈ Blocks.euler2DDomain gamma)
    {charge₀ charge₁ allowance₀ allowance₁ : ℝ}
    (stage₀ : EulerBoundary.totalEntropy mesh gamma first - EulerBoundary.totalEntropy mesh gamma u +
      dt * charge₀ ≤ allowance₀)
    (stage₁ : EulerBoundary.totalEntropy mesh gamma second - EulerBoundary.totalEntropy mesh gamma first +
      dt * charge₁ ≤ allowance₁) :
    EulerBoundary.totalEntropy mesh gamma (EulerBoundary.blendStates (1/2) u (1/2) second) -
      EulerBoundary.totalEntropy mesh gamma u + dt * ((charge₀ + charge₁)/2) ≤
        (allowance₀ + allowance₁)/2 := by
  have h := EulerBoundary.totalEntropy_blend mesh hg positive hu hs
    (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  linarith only [stage₀, stage₁, h]

theorem reconstructionBlend_ssprk3 {gamma dt : ℝ} {n ni nb : Nat}
    (mesh : Mesh2D.Mesh ℝ n ni nb) (hg : 1 < gamma) (positive : ∀ i : Fin n, 0 < mesh.volume[i])
    {u u₁ u₂ u₄ : Mesh2D.Values (Fin 4 → ℝ) n}
    (hu : ∀ i : Fin n, u[i] ∈ Blocks.euler2DDomain gamma)
    (h₂ : ∀ i : Fin n, u₂[i] ∈ Blocks.euler2DDomain gamma)
    (h₄ : ∀ i : Fin n, u₄[i] ∈ Blocks.euler2DDomain gamma)
    {b₀ b₁ b₃ j₀ j₁ j₃ : ℝ}
    (first : EulerBoundary.totalEntropy mesh gamma u₁ - EulerBoundary.totalEntropy mesh gamma u + dt*b₀ ≤ j₀)
    (second : EulerBoundary.totalEntropy mesh gamma u₂ - EulerBoundary.totalEntropy mesh gamma u₁ + dt*b₁ ≤ j₁)
    (third : EulerBoundary.totalEntropy mesh gamma u₄ -
      EulerBoundary.totalEntropy mesh gamma (EulerBoundary.blendStates (3/4) u (1/4) u₂) + dt*b₃ ≤ j₃) :
    EulerBoundary.totalEntropy mesh gamma (EulerBoundary.blendStates (1/3) u (2/3) u₄) -
      EulerBoundary.totalEntropy mesh gamma u + dt*((b₀+b₁)/6 + (2/3)*b₃) ≤ (j₀+j₁)/6 + (2/3)*j₃ := by
  simpa only [mul_zero, zero_div, add_zero, sub_zero] using EulerBoundary.physicalSSP_entropy_budget mesh hg positive
    hu h₂ h₄ (d₀ := 0) (d₁ := 0) (d₃ := 0) (by simpa using first) (by simpa using second) (by simpa using third)

/-- The arithmetic contribution is the signed entropy difference from
the Shu–Osher input combination on the recorded machine words. -/
theorem reconstructionBlend_rounded_ssprk2 {h₀ h₁ h₂ h₃ dt b₀ b₁ j₀ j₁ d : ℝ}
    (first : h₁ - h₀ + dt*b₀ ≤ j₀)
    (second : h₂ - h₁ + dt*b₁ ≤ j₁)
    (combination : h₃ - (h₀/2 + h₂/2) ≤ d) :
    h₃ - h₀ + dt*((b₀+b₁)/2) ≤ (j₀+j₁)/2 + d := by
  linarith only [first, second, combination]

/-- The first SSPRK3 combination defect is transported through the final
combination with weight two thirds. The final defect has weight one. -/
theorem reconstructionBlend_rounded_ssprk3
    {h₀ h₁ h₂ h₃ h₄ h₅ dt b₀ b₁ b₃ j₀ j₁ j₃ d₂ d₄ : ℝ}
    (first : h₁ - h₀ + dt*b₀ ≤ j₀)
    (second : h₂ - h₁ + dt*b₁ ≤ j₁)
    (middle : h₃ - ((3/4)*h₀ + h₂/4) ≤ d₂)
    (last : h₄ - h₃ + dt*b₃ ≤ j₃)
    (combination : h₅ - (h₀/3 + (2/3)*h₄) ≤ d₄) :
    h₅ - h₀ + dt*((b₀+b₁)/6 + (2/3)*b₃) ≤
      (j₀+j₁)/6 + (2/3)*j₃ + (2/3)*d₂ + d₄ := by
  linarith only [first, second, middle, last, combination]

end CFDLean.Exec.FV.Contracts.EulerHO
