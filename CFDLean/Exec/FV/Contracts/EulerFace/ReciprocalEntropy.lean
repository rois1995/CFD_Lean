import CFDLean.Exec.FV.Contracts.EulerFace.Entropy

/-! Convex feasibility in the reciprocal Rusanov speed, including the zero limit. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.EulerFace

open Multidimensional

variable {k : Nat}
local notation "X" => Fin k → ℝ

def reciprocalBar (physical : X → X) (xi : ℝ) (left right : X) : X :=
  (1 / 2 : ℝ) • (left + right) - (xi / 2) • (physical right - physical left)

def reciprocalEntropyCeiling (entropy normalFlux : X → ℝ) (xi : ℝ) (left right : X) : ℝ :=
  (entropy left + entropy right) / 2 - (xi / 2) * (normalFlux right - normalFlux left)

def ReciprocalFeasible (domain : Set X) (entropy : X → ℝ) (physical : X → X)
    (normalFlux : X → ℝ) (xi : ℝ) (left right : X) : Prop :=
  reciprocalBar physical xi left right ∈ domain ∧
  entropy (reciprocalBar physical xi left right) ≤ reciprocalEntropyCeiling entropy normalFlux xi left right

theorem reciprocalFeasible_inv (domain : Set X) (entropy : X → ℝ) (physical : X → X)
    (normalFlux : X → ℝ) (a : ℝ) (left right : X) :
    ReciprocalFeasible domain entropy physical normalFlux (1 / a) left right ↔
    RusanovFaceEntropy domain entropy physical normalFlux a left right := by
  have half : (1 : ℝ) / a / 2 = 1 / (2 * a) := by ring
  have flux : 1 / (2 * a) * (normalFlux right - normalFlux left) =
      (normalFlux right - normalFlux left) / (2 * a) := by ring
  simp only [ReciprocalFeasible, reciprocalBar, reciprocalEntropyCeiling, RusanovFaceEntropy,
    rusanovBar, half, flux]

private theorem feasible_zero {domain : Set X} {entropy : X → ℝ} (convex : ConvexOn ℝ domain entropy)
    (physical : X → X) (normalFlux : X → ℝ) {left right : X}
    (hl : left ∈ domain) (hr : right ∈ domain) :
    ReciprocalFeasible domain entropy physical normalFlux 0 left right := by
  have halfNonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have h : reciprocalBar physical 0 left right = (1 / 2 : ℝ) • left + (1 / 2 : ℝ) • right := by
    simp [reciprocalBar, smul_add]
  rw [ReciprocalFeasible, h]
  refine ⟨convex.1 hl hr halfNonneg halfNonneg sum, ?_⟩
  have jensen := convex.2 hl hr halfNonneg halfNonneg sum
  simp only [reciprocalEntropyCeiling, zero_div, zero_mul, sub_zero, smul_eq_mul] at jensen ⊢
  linarith only [jensen]

private theorem scaleFeasible {domain : Set X} {entropy : X → ℝ} (convex : ConvexOn ℝ domain entropy)
    {physical : X → X} {normalFlux : X → ℝ} {left right : X}
    (hl : left ∈ domain) (hr : right ∈ domain) {xi scale : ℝ} (lo : 0 ≤ scale) (hi : scale ≤ 1)
    (feasible : ReciprocalFeasible domain entropy physical normalFlux xi left right) :
    ReciprocalFeasible domain entropy physical normalFlux (scale * xi) left right := by
  have hzero := feasible_zero convex physical normalFlux hl hr
  have complement := sub_nonneg.mpr hi
  have sum : 1 - scale + scale = 1 := sub_add_cancel _ _
  have mix : reciprocalBar physical (scale * xi) left right =
      (1 - scale) • reciprocalBar physical 0 left right + scale • reciprocalBar physical xi left right := by
    funext j
    simp only [reciprocalBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have ceiling : reciprocalEntropyCeiling entropy normalFlux (scale * xi) left right =
    (1 - scale) * reciprocalEntropyCeiling entropy normalFlux 0 left right +
      scale * reciprocalEntropyCeiling entropy normalFlux xi left right := by
    unfold reciprocalEntropyCeiling
    ring
  rw [ReciprocalFeasible, mix, ceiling]
  refine ⟨convex.1 hzero.1 feasible.1 complement lo sum, ?_⟩
  exact (convex.2 hzero.1 feasible.1 complement lo sum).trans
    (add_le_add (mul_le_mul_of_nonneg_left hzero.2 complement) (mul_le_mul_of_nonneg_left feasible.2 lo))

/-- A feasible positive reciprocal speed has a feasible prefix from the exact zero limit. -/
theorem reciprocalFeasible_prefix {domain : Set X} {entropy : X → ℝ} (convex : ConvexOn ℝ domain entropy)
    {physical : X → X} {normalFlux : X → ℝ} {left right : X}
    (hl : left ∈ domain) (hr : right ∈ domain) {xi smaller : ℝ} (lo : 0 ≤ smaller) (hi : smaller ≤ xi)
    (feasible : ReciprocalFeasible domain entropy physical normalFlux xi left right) :
    ReciprocalFeasible domain entropy physical normalFlux smaller left right := by
  rcases (lo.trans hi).eq_or_lt with hz | positive
  · have eq : smaller = 0 := le_antisymm (hi.trans (le_of_eq hz.symm)) lo
    rw [eq]
    exact feasible_zero convex physical normalFlux hl hr
  · have low : 0 ≤ smaller / xi := div_nonneg lo positive.le
    have high : smaller / xi ≤ 1 := (div_le_one positive).2 hi
    have result := scaleFeasible convex hl hr low high feasible
    rwa [div_mul_cancel₀ _ positive.ne'] at result

theorem reciprocalInfeasible_suffix {domain : Set X} {entropy : X → ℝ}
    (convex : ConvexOn ℝ domain entropy) {physical : X → X} {normalFlux : X → ℝ} {left right : X}
    (hl : left ∈ domain) (hr : right ∈ domain) {xi larger : ℝ} (pos : 0 ≤ xi) (order : xi ≤ larger)
    (refused : ¬ ReciprocalFeasible domain entropy physical normalFlux xi left right) :
    ¬ ReciprocalFeasible domain entropy physical normalFlux larger left right := by
  intro feasible
  exact refused (reciprocalFeasible_prefix convex hl hr pos order feasible)

private theorem physical_reverse (g : ℝ) (n : Mesh2D.Area ℝ) :
    Mesh2D.Euler.physical g (-n.1, -n.2) = fun u => -Mesh2D.Euler.physical g n u := by
  funext u k
  let m := Mesh2D.Euler.normalMomentum u n
  let p := Mesh2D.Euler.pressure g u
  have reverse : Mesh2D.Euler.normalMomentum u (-n.1, -n.2) = -m := by
    dsimp [m, Mesh2D.Euler.normalMomentum]
    ring
  unfold Mesh2D.Euler.physical
  rw [reverse]
  fin_cases k
  · rfl
  · change u 1 * (-m / u 0) + p * -n.1 = -(u 1 * (m / u 0) + p * n.1)
    ring
  · change u 2 * (-m / u 0) + p * -n.2 = -(u 2 * (m / u 0) + p * n.2)
    ring
  · change (u 3 + p) * (-m / u 0) = -((u 3 + p) * (m / u 0))
    ring

theorem phi_reverse (g : ℝ) (n : Mesh2D.Area ℝ) (a : ℝ) (l r : RealState) :
    phi g (-n.1, -n.2) a r l = phi g n a l r := by
  have reverseFlux (u : RealState) :
      eulerEntropyFlux g (-n.1, -n.2) u = -eulerEntropyFlux g n u := by
    unfold eulerEntropyFlux Mesh2D.Euler.normalMomentum
    dsimp
    ring
  unfold phi
  rw [physical_reverse, rusanovBar_reverse, reverseFlux, reverseFlux]
  ring

end CFDLean.Exec.FV.Contracts.EulerFace
