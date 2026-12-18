import CFDLean.Exec.FV.Contracts.EulerBoundary.StageLedger

/-! Composition with the two actual convex blends in the shared SSPRK3 tableau. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Mesh2D (Values)
open Mesh2D.Euler (State)
open Multidimensional (physicalEulerEntropy physicalEulerEntropy_convex)
open scoped BigOperators

theorem ssprk3_timed {X : Type} (fe : ℝ → ℝ → X → X) (blend : ℝ → X → ℝ → X → X)
    (time dt : ℝ) (u : X) :
    runTableau (M := Id) (ssprk3Tableau (1 : ℝ)) (fun a t step => t+a*step)
      (fun _ => fe) (fun _ => blend) time dt u =
      blend (1/3) u (2/3)
        (fe (time + dt/2) dt (blend (3/4) u (1/4) (fe (time+dt) dt (fe time dt u)))) := by
  change blend Scalar.third u Scalar.twoThirds
    (fe (time + Scalar.half*dt) dt (blend Scalar.threeQuarters u Scalar.quarter
      (fe (time + 1*dt) dt (fe (time + 0*dt) dt u)))) = _
  have half : (Scalar.half : ℝ) * dt = dt/2 := by
    change (1/2 : ℝ)*dt = dt/2
    ring
  simp only [half, one_mul, zero_mul, add_zero, Scalar.third, Scalar.twoThirds, Scalar.threeQuarters,
    Scalar.quarter]

variable {n ni nb : Nat}

def blendStates (a : ℝ) (u : Values (State ℝ) n) (b : ℝ) (v : Values (State ℝ) n) :
    Values (State ℝ) n := Vector.ofFn fun i => a • u[i] + b • v[i]

theorem amount_blend (mesh : Mesh2D.Mesh ℝ n ni nb) (a b : ℝ) (u v : Values (State ℝ) n) :
    amount mesh (blendStates a u b v) = a • amount mesh u + b • amount mesh v := by
  unfold amount blendStates
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp only [smul_smul, mul_comm]

theorem totalEntropy_blend (mesh : Mesh2D.Mesh ℝ n ni nb) {gamma a b : ℝ} (hg : 1 < gamma)
    (positive : ∀ i : Fin n, 0 < mesh.volume[i])
    {u v : Values (State ℝ) n} (hu : ∀ i : Fin n, u[i] ∈ Blocks.euler2DDomain gamma)
    (hv : ∀ i : Fin n, v[i] ∈ Blocks.euler2DDomain gamma) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b = 1) :
    totalEntropy mesh gamma (blendStates a u b v) ≤
      a * totalEntropy mesh gamma u + b * totalEntropy mesh gamma v := by
  unfold totalEntropy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have atCell : (blendStates a u b v)[i] = a • u[i] + b • v[i] := by
    simp only [blendStates, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [atCell]
  have bound := mul_le_mul_of_nonneg_left
    ((physicalEulerEntropy_convex hg).2 (hu i) (hv i) ha hb sum) (positive i).le
  exact bound.trans_eq (by simp only [Fin.getElem_fin]; ring)

theorem physicalSSP_component_balance (mesh : Mesh2D.Mesh ℝ n ni nb) (dt : ℝ)
    {u u₁ u₂ u₄ : Values (State ℝ) n} {b₀ b₁ b₃ : State ℝ}
    (first : amount mesh u₁ = amount mesh u - dt • b₀)
    (second : amount mesh u₂ = amount mesh u₁ - dt • b₁)
    (third : amount mesh u₄ = amount mesh (blendStates (3/4) u (1/4) u₂) - dt • b₃) :
    amount mesh (blendStates (1/3) u (2/3) u₄) =
      amount mesh u - dt • ((1/6 : ℝ) • (b₀ + b₁) + (2/3 : ℝ) • b₃) := by
  rw [amount_blend, third, amount_blend, second, first]
  funext k
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem physicalSSP_entropy_budget (mesh : Mesh2D.Mesh ℝ n ni nb) {gamma dt : ℝ}
    (hg : 1 < gamma) (positive : ∀ i : Fin n, 0 < mesh.volume[i])
    {u u₁ u₂ u₄ : Values (State ℝ) n}
    (initial : ∀ i : Fin n, u[i] ∈ Blocks.euler2DDomain gamma)
    (second_ok : ∀ i : Fin n, u₂[i] ∈ Blocks.euler2DDomain gamma)
    (last_ok : ∀ i : Fin n, u₄[i] ∈ Blocks.euler2DDomain gamma)
    {b₀ b₁ b₃ r₀ r₁ r₃ d₀ d₁ d₃ : ℝ}
    (first : totalEntropy mesh gamma u₁ - totalEntropy mesh gamma u + dt*b₀ ≤ r₀ - dt*d₀)
    (second : totalEntropy mesh gamma u₂ - totalEntropy mesh gamma u₁ + dt*b₁ ≤ r₁ - dt*d₁)
    (third : totalEntropy mesh gamma u₄ - totalEntropy mesh gamma (blendStates (3/4) u (1/4) u₂) +
      dt*b₃ ≤ r₃ - dt*d₃) :
    totalEntropy mesh gamma (blendStates (1/3) u (2/3) u₄) - totalEntropy mesh gamma u +
      dt*((b₀+b₁)/6 + (2/3)*b₃) ≤ (r₀+r₁)/6 + (2/3)*r₃ - dt*((d₀+d₁)/6 + (2/3)*d₃) := by
  have middle := totalEntropy_blend mesh hg positive initial second_ok
    (show 0 ≤ (3/4 : ℝ) by norm_num) (show 0 ≤ (1/4 : ℝ) by norm_num) (by norm_num)
  have last := totalEntropy_blend mesh hg positive initial last_ok
    (show 0 ≤ (1/3 : ℝ) by norm_num) (show 0 ≤ (2/3 : ℝ) by norm_num) (by norm_num)
  linarith only [first, second, third, middle, last]

end CFDLean.Exec.FV.Contracts.EulerBoundary
