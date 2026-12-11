import CFDLean.Verification.BurgersE0Challenge
import CFDLean.Exec.FV.Instances.BurgersPeriodic

/-! E0 obligations for the shared uniform periodic execution path. The mathematical
reference is the independently specified E0 Rusanov map, including its SSPRK3 formula. -/
noncomputable section

namespace CFDLean.Verification.BurgersE0SharedChallenge

open CFDLean.Exec CFDLean.Exec.FV1D.Compatibility
open BurgersE0Challenge (Represents eulerStep ssprk3 EntriesBetween)

def EulerStepRefines : Prop :=
  ∀ (n : ℕ) [NeZero n] (dx dt : ℝ) (a : Array ℝ) (u : Fin n → ℝ),
    Represents a u → Represents (uniformBurgersFirstOrder dx dt a) (eulerStep dx dt u)

def SSPRK3StepRefines : Prop :=
  ∀ (n : ℕ) [NeZero n] (dx dt : ℝ) (a : Array ℝ) (u : Fin n → ℝ),
    Represents a u → Represents (uniformBurgersSchedule .ssprk3 dx dt a) (ssprk3 (eulerStep dx dt) u)

def SSPRK3RunRefines : Prop :=
  ∀ (n : ℕ) [NeZero n] (dx dt : ℝ) (a : Array ℝ) (u : Fin n → ℝ) (k : ℕ),
    Represents a u → Represents (run (uniformBurgersSchedule .ssprk3 dx dt) k a)
      ((ssprk3 (eulerStep dx dt))^[k] u)

def SSPRK3RunBounds : Prop :=
  ∀ (dx dt m M : ℝ) (a : Array ℝ) (k : ℕ),
    0 < dx → 0 ≤ dt → 2 * (dt * max |m| |M|) ≤ dx → EntriesBetween m M a →
    EntriesBetween m M (run (uniformBurgersSchedule .ssprk3 dx dt) k a)

def SSPRK3RunSum : Prop :=
  ∀ (dx dt : ℝ) (a : Array ℝ) (k : ℕ), dx ≠ 0 →
    sumArray (run (uniformBurgersSchedule .ssprk3 dx dt) k a) = sumArray a

def SSPRK3RunTotalVariation : Prop :=
  ∀ (dx dt m M : ℝ) (a : Array ℝ) (k : ℕ),
    0 < dx → 0 ≤ dt → 2 * (dt * max |m| |M|) ≤ dx → EntriesBetween m M a →
    totalVariationArray (run (uniformBurgersSchedule .ssprk3 dx dt) k a) ≤ totalVariationArray a

end CFDLean.Verification.BurgersE0SharedChallenge
