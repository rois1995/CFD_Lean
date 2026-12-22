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

private def refine {M : Type → Type} [Monad M] {Failure Observation : Type}
    {Receipt : Rat → Type}
    (check : (t : Rat) → M (Except Failure (Receipt t) × Observation))
    (lower : CheckedFactor Receipt) (upper : Rat)
    (ordered : lower.value ≤ upper) (bounded : upper ≤ 1)
    (trials : Array (FactorTrial Failure × Observation)) :
    Nat → M (CheckedFactor Receipt × Array (FactorTrial Failure × Observation))
  | 0 => pure (lower, trials)
  | remaining + 1 => do
    let middle := (lower.value + upper) / 2
    have low : lower.value ≤ middle := by dsimp [middle]; linarith
    have high : middle ≤ upper := by dsimp [middle]; linarith
    let (result, observed) ← check middle
    match result with
    | .error problem =>
      refine check lower middle low (high.trans bounded)
        (trials.push (⟨middle, some problem⟩, observed)) remaining
    | .ok receipt =>
      refine check ⟨middle, lower.nonnegative.trans low, high.trans bounded, receipt⟩
        upper high bounded (trials.push (⟨middle, none⟩, observed)) remaining

/-- The outer monad carries failures that must stop the search. Only an
ordinary trial refusal moves the upper endpoint. -/
def selectFactorObserving {M : Type → Type} [Monad M] {Failure Observation : Type}
    {Receipt : Rat → Type}
    (check : (t : Rat) → M (Except Failure (Receipt t) × Observation)) (zero : Receipt 0) :
    M (CheckedFactor Receipt × Array (FactorTrial Failure × Observation)) := do
  let (result, observed) ← check 1
  match result with
  | .ok receipt => return (⟨1, by decide, le_refl _, receipt⟩, #[(⟨1, none⟩, observed)])
  | .error problem =>
    refine check ⟨0, le_refl _, by decide, zero⟩ 1 (show (0 : Rat) ≤ 1 by decide) (le_refl _)
      #[(⟨1, some problem⟩, observed)] 24

/-- An inconclusive trial arrives as a failure and can only move the upper endpoint. -/
def selectFactor {Failure : Type} {Receipt : Rat → Type}
    (check : (t : Rat) → Except Failure (Receipt t)) (zero : Receipt 0) :
    CheckedFactor Receipt × Array (FactorTrial Failure) := Id.run do
  let (choice, trials) ← selectFactorObserving (M := Id) (fun factor => (check factor, ())) zero
  return (choice, trials.map Prod.fst)

end CFDLean.Exec.FV.Contracts.EulerHO
