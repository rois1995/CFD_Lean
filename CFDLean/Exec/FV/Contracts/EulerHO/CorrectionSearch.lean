import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! EPO and conservative face blending retain the last checked dyadic factor. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

structure CheckedFactor (Receipt : Rat → Type) where
  value : Rat
  nonnegative : 0 ≤ value
  atMostOne : value ≤ 1
  receipt : Receipt value

structure FactorTrial (Failure : Type) where
  value : Rat
  failure : Option Failure

private def refine {Failure : Type} {Receipt : Rat → Type}
    (check : (t : Rat) → Except Failure (Receipt t))
    (lower : CheckedFactor Receipt) (upper : Rat)
    (ordered : lower.value ≤ upper) (bounded : upper ≤ 1)
    (trials : Array (FactorTrial Failure)) :
    Nat → CheckedFactor Receipt × Array (FactorTrial Failure)
  | 0 => (lower, trials)
  | remaining + 1 =>
    let middle := (lower.value + upper) / 2
    have low : lower.value ≤ middle := by dsimp [middle]; linarith
    have high : middle ≤ upper := by dsimp [middle]; linarith
    match check middle with
    | .error problem => refine check lower middle low (high.trans bounded)
        (trials.push ⟨middle, some problem⟩) remaining
    | .ok receipt => refine check ⟨middle, lower.nonnegative.trans low, high.trans bounded, receipt⟩
        upper high bounded (trials.push ⟨middle, none⟩) remaining

/-- An inconclusive trial arrives as a failure and can only move the upper endpoint. -/
def selectFactor {Failure : Type} {Receipt : Rat → Type}
    (check : (t : Rat) → Except Failure (Receipt t)) (zero : Receipt 0) :
    CheckedFactor Receipt × Array (FactorTrial Failure) :=
  match check 1 with
  | .ok receipt => (⟨1, by decide, le_refl _, receipt⟩, #[⟨1, none⟩])
  | .error problem =>
    refine check ⟨0, le_refl _, by decide, zero⟩ 1 (show (0 : Rat) ≤ 1 by decide) (le_refl _)
      #[⟨1, some problem⟩] 24

end CFDLean.Exec.FV.Contracts.EulerHO
