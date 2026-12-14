import CFDLean.Exec.FV.Kernel
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace CFDLean.Exec.FV.Contracts

variable {S : Type} [AddCommGroup S] [Module ℝ S]

/-- Compatibility of an executable real model with its mathematical state space. -/
structure RealStateOps (model : Model ℝ ℝ S) : Prop where
  zero : model.zero = 0
  add : model.add = (· + ·)
  sub : model.sub = (· - ·)
  scale : model.scale = (· • ·)

variable (model : Model ℝ ℝ S) (ops : RealStateOps model)

/-- The zero-rate branch uses an endpoint, whose weight is zero in the cell update. -/
def barState (area : ℝ) (left right : S) : S :=
  let rate := model.speed area left right
  if rate = 0 then left else
    (1/2 : ℝ) • (left + right) - (1/(2*rate)) • (model.flux area right - model.flux area left)

include ops

theorem rusanov_eq (area : ℝ) (left right : S) :
    rusanov model (1/2) area left right =
      (1/2 : ℝ) • (model.flux area left + model.flux area right) -
        (model.speed area left right * (1/2)) • (right - left) := by
  change model.sub (model.scale _ (model.add _ _)) (model.scale _ (model.sub _ _)) = _
  rw [ops.sub, ops.add, ops.scale]

theorem rusanov_zero (area : ℝ) (left right : S) (hz : model.speed area left right = 0) :
    rusanov model (1/2) area left right = (1/2 : ℝ) • (model.flux area left + model.flux area right) := by
  rw [rusanov_eq model ops, hz, zero_mul, zero_smul, sub_zero]

/-- Both one-sided corrections refer to the same stored face transfer. -/
theorem rusanov_face (area : ℝ) (left right : S)
    (compatible : model.speed area left right = 0 → model.flux area left = model.flux area right) :
    let rate := model.speed area left right
    let bar := barState model area left right
    let H := rusanov model (1/2) area left right
    H = model.flux area left + rate • (left - bar) ∧
      H = model.flux area right - rate • (right - bar) := by
  dsimp only
  rw [rusanov_eq model ops]
  by_cases hz : model.speed area left right = 0
  · simp only [hz, zero_mul, zero_smul, sub_zero, add_zero, compatible hz]
    constructor <;> module
  · simp only [barState, ite_eq_right hz]
    constructor <;> match_scalars <;> field_simp [hz] <;> ring

theorem rusanov_reverse (area : ℝ) (left right : S)
    (oddFlux : ∀ u, model.flux (-area) u = -model.flux area u)
    (sameSpeed : model.speed (-area) right left = model.speed area left right) :
    rusanov model (1/2) (-area) right left = -rusanov model (1/2) area left right := by
  rw [rusanov_eq model ops, rusanov_eq model ops, oddFlux, oddFlux, sameSpeed]
  module

end CFDLean.Exec.FV.Contracts
