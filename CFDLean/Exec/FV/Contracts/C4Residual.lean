import CFDLean.Exec.FV.Instances.AdvectionDiffusion
import CFDLean.Exec.FV.PeriodicRefinement
import CFDLean.Exec.E1.ExactStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CFDLean.Exec.FV.Periodic1D.AdvectionDiffusion

open scoped BigOperators

noncomputable section

variable {n : Nat}

def convectiveFaces (a : ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  a * (if 0 ≤ a then u i else u (nextIdx i))

def diffusiveFaces (width κ : ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  diffusion width κ (u i) (u (nextIdx i))

theorem scatter_split (width a κ : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    let w : Fin n → ℝ := fun _ => width
    let model := Instances.advection a
    let reduction := scatter (m := mesh w 1) model (cellIndex w 1)
    reduction (fun j => convectiveFaces a u j + diffusiveFaces width κ u j) i =
      reduction (convectiveFaces a u) i + reduction (diffusiveFaces width κ u) i := by
  dsimp only
  simp only [scatter_eq_gather (fun _ : Fin n => width) 1 (Instances.advection a) rfl rfl rfl, gather_apply]
  change (_ + _) - (_ + _) = (_ - _) + (_ - _)
  ring

theorem face_scatter_balance (width a κ : ℝ) (u : Fin n → ℝ) :
    let w : Fin n → ℝ := fun _ => width
    let model := Instances.advection a
    let reduction := scatter (m := mesh w 1) model (cellIndex w 1)
    (∑ i, reduction (convectiveFaces a u) i) = 0 ∧
      (∑ i, reduction (diffusiveFaces width κ u) i) = 0 :=
  ⟨sum_scatter _ _ _ rfl rfl rfl _, sum_scatter _ _ _ rfl rfl rfl _⟩

section Exact

variable {α : Type} [_root_.Field α] [LinearOrder α] [DecidableLE α]

private local instance exactScalar : Scalar α where
  abs := abs
  max := max
  two := 2
  half := 1 / 2
  third := 1 / 3
  twoThirds := 2 / 3
  quarter := 1 / 4
  threeQuarters := 3 / 4

private def exactConvectiveFaces (a : α) (u : Fin n → α) (i : Fin n) : α :=
  a * (if 0 ≤ a then u i else u (nextIdx i))

private def exactDiffusionFaces (width κ : α) (u : Fin n → α) (i : Fin n) : α :=
  diffusion width κ (u i) (u (nextIdx i))

private theorem exact_residual_eq (width a κ time : α) (source : α → Fin n → α) (u : Fin n → α) (i : Fin n) :
    residual width a κ source time u i =
      gather (· - ·) (exactConvectiveFaces a u) i + gather (· - ·) (exactDiffusionFaces width κ u) i -
        width * source time i := by
  let w : Fin n → α := fun _ => width
  let model := Instances.advection a
  let trace := lift (m := mesh w 1) model (scalarComponents α) firstOrder
    (fun c => #[c]) (cellIndex w 1) (incidenceIndex w 1)
  change fvResidual (m := mesh w 1) model (cellIndex w 1) trace (combined width a κ)
    (fun _ _ tag _ => nomatch tag) time u i - width * source time i = _
  unfold fvResidual Internal.assemble
  rw [scatter_eq_gather w 1 model rfl rfl rfl]
  have liftAt (j : Fin n) (side : Bool) : trace u (j, side) = u j := by
    unfold trace
    rw [lift_pair w 1 model _ _ (fun c => #[c]) u j side rfl]
    cases side <;> simp [model, Instances.advection, scalarComponents, firstOrder]
  have faceAt (j : Fin n) :
      transfers (m := mesh w 1) (combined width a κ) (fun _ _ tag _ => nomatch tag)
        time (trace u) j = exactConvectiveFaces a u j + exactDiffusionFaces width κ u j := by
    change combined width a κ 1 (trace u (j, true)) (trace u (nextIdx j, false)) = _
    rw [liftAt, liftAt]
    simp [combined, exactConvectiveFaces, exactDiffusionFaces, upwind]
  simp only [gather_apply, show model.sub = (· - ·) by rfl, faceAt]
  ring

private theorem exact_step_eq (width a κ time dt : α) (source : α → Fin n → α) (u : Fin n → α) (i : Fin n) :
    step width a κ source time dt u i =
      u i - (dt / width) * (gather (· - ·) (exactConvectiveFaces a u) i +
        gather (· - ·) (exactDiffusionFaces width κ u) i - width * source time i) := by
  change u i - (dt / width) * residual width a κ source time u i = _
  rw [exact_residual_eq]

end Exact

theorem residual_eq (width a κ time : ℝ) (source : ℝ → Fin n → ℝ) (u : Fin n → ℝ) (i : Fin n) :
    residual width a κ source time u i =
      gather (· - ·) (convectiveFaces a u) i + gather (· - ·) (diffusiveFaces width κ u) i -
        width * source time i := exact_residual_eq width a κ time source u i

theorem step_eq (width a κ time dt : ℝ) (source : ℝ → Fin n → ℝ) (u : Fin n → ℝ) (i : Fin n) :
    step width a κ source time dt u i =
      u i - (dt / width) * (gather (· - ·) (convectiveFaces a u) i +
        gather (· - ·) (diffusiveFaces width κ u) i - width * source time i) := by
  change u i - (dt / width) * residual width a κ source time u i = _
  rw [residual_eq]

open scoped CFDLean.Exec.E1 in
theorem cast_step (width a κ time dt : ℚ) (source : ℚ → Fin n → ℚ) (u : Fin n → ℚ) (i : Fin n) :
    ((step (α := ℚ) width a κ source time dt u i : ℚ) : ℝ) =
      step (α := ℝ) (width : ℝ) (a : ℝ) (κ : ℝ) (fun _ j => (source time j : ℝ))
        (time : ℝ) (dt : ℝ) (fun j => (u j : ℝ)) i := by
  rw [exact_step_eq (α := ℚ), exact_step_eq (α := ℝ)]
  by_cases ha : 0 ≤ a <;> simp [exactConvectiveFaces, exactDiffusionFaces, diffusion, Rat.cast_nonneg, ha]

theorem zero_diffusion_and_source (width a time dt : ℝ) (u : Fin n → ℝ) :
    step width a 0 (fun _ _ => 0) time dt u =
      (advectionStep (fun _ : Fin n => width) a firstOrder time dt u).get := by
  rw [advectionStep, advancePeriodic_get]
  have transfer : combined width a 0 = upwind (fun area => a * area) := by
    funext area left right
    simp [combined, diffusion]
  funext i
  simp [step, residual, transfer, periodicOperator, Internal.periodicOperator,
    Internal.fvResidualProfile, advanceFV, fvOperator, Instances.advection]
  exact Or.inl rfl

theorem balance (width a κ time dt : ℝ) (positiveWidth : 0 < width)
    (source : ℝ → Fin n → ℝ) (u : Fin n → ℝ) :
    (∑ i, width * step width a κ source time dt u i) =
      (∑ i, width * u i) + dt * ∑ i, width * source time i := by
  let w : Fin n → ℝ := fun _ => width
  let model := Instances.advection a
  have zero (f : Fin n → ℝ) : ∑ i, gather (· - ·) f i = 0 := by
    have result := sum_scatter w 1 model rfl rfl rfl f
    rwa [scatter_eq_gather w 1 model rfl rfl rfl] at result
  have cancel (i : Fin n) :
      width * step width a κ source time dt u i =
        width * u i - dt * gather (· - ·) (convectiveFaces a u) i -
          dt * gather (· - ·) (diffusiveFaces width κ u) i +
          dt * (width * source time i) := by
    rw [step_eq]
    field_simp [ne_of_gt positiveWidth] ; ring
  calc
    _ = ∑ i, (width * u i - dt * gather (· - ·) (convectiveFaces a u) i -
        dt * gather (· - ·) (diffusiveFaces width κ u) i + dt * (width * source time i)) :=
      Finset.sum_congr rfl fun i _ => cancel i
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        zero, mul_zero, sub_zero]

end
end CFDLean.Exec.FV.Periodic1D.AdvectionDiffusion
