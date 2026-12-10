import CFDLean.Exec.FV.Contracts.DyadicEvidence
import CFDLean.Exec.FV.Contracts.APriori

/-! FP2-TRAJ. The exact prefix follows the decoded schedule; the native trace
must use the actual observed Forward Euler step. -/
set_option warningAsError false

namespace CFDLeanFP.BurgersFE
open CFDLean CFDLean.Exec FV.Contracts.APriori
open E1 E1.Interval

theorem trajectory_prefix {n : Nat} [NeZero n] {width : Float} {B₀ B d T : ℚ}
    (steps K : Nat) (count : steps ≤ K)
    (native : Nat → Fin n → Float) (dt : Nat → Float) (times : Nat → ℚ) (initial : Fin n → ℚ)
    (widthDecoded : E1.value width = some d) (positiveWidth : 0 < d)
    (initialDecoded : ∀ i, E1.value (native 0 i) = some (initial i))
    (initialBound : ∀ i, |initial i| ≤ B₀) (enlarged : B₀ ≤ B) (nonnegativeCap : 0 ≤ T)
    (schedule : ∀ j < steps, E1.value (dt j) = some (times j) ∧ 0 ≤ times j ∧ times j ≤ T)
    (observed : ∀ j < steps,
      let old := Array.ofFn (native j)
      let physics := FV1DDriver.burgersPhysics .firstOrder (.uniform width) old.size
      Array.ofFn (native (j+1)) = (FV1DDriver.observedStep (M := Id) .forwardEuler (fun _ _ => ())
        (physics.fe (dt j)) physics.blend old : Array Float))
    (safe : (forwardEuler B d T).peak ≤ maxFinite)
    (cfl : 4 * B * T ≤ d)
    (retained : B₀ + (K : ℚ) * (forwardEuler B d T).error ≤ B)
    (k : Nat) (within : k ≤ steps) :
    let D := (forwardEuler B d T).error
    let exactState := ((List.range k).map times).foldl
      (fun state t => Restart.realStep .forwardEuler d t state) (Restart.real initial)
    ∃ qs : Fin n → ℚ, (∀ i, E1.value (native k i) = some (qs i)) ∧
      (∀ i, |qs i| ≤ B₀ + (k : ℚ) * D) ∧
      exactState ∈ Set.Icc (fun _ => -(B₀ : ℝ)) (fun _ => (B₀ : ℝ)) ∧
      (d : ℝ) * Time.l1Distance (Restart.real qs) exactState ≤ (k : ℝ) * n * (d : ℝ) * (D : ℝ) := sorry

end CFDLeanFP.BurgersFE
