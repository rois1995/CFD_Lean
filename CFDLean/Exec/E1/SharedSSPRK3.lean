import CFDLean.Exec.E1.SSPRK3
import CFDLean.Exec.FV.SpatialCompatibility

namespace CFDLean.Exec.E1.SSPRK3

open CFDLean.Exec CFDLean.Exec.FV1D.Compatibility CFDLean.Time
open scoped BigOperators

/-- Read all five observations from the shared autonomous SSPRK3 tableau. -/
def observeShared (dx dt : Float) (old : Array Float) (budget : Budgets) : Step :=
  -- The autonomous actions ignore the time coefficients, including the tableau parameter.
  let tab := FV.ssprk3Tableau (0 : Float)
  let slots : Vector (Array Float) 6 := FV.runTableau.evaluate (M := Id) tab
    (T := Unit) (fun _ _ _ => ()) (fun _ _ _ => uniformBurgersFirstOrder dx dt)
    (fun _ => axpby) () () old tab.count (Nat.le_refl _)
  ⟨dt, slots[1], slots[2], slots[3], slots[4], slots[5], budget⟩

noncomputable def sharedExactTrajectory (dx : ℝ) (dt : ℕ → ℝ)
    (initial : Array ℝ) : ℕ → Array ℝ
  | 0 => initial
  | k+1 => runAutonomous (FV.ssprk3Tableau (@Zero.zero ℝ Scalar.toZero))
      (uniformBurgersFirstOrder dx (dt k)) axpby (sharedExactTrajectory dx dt initial k)

theorem observeShared_eq (dx dt : Float) (old : Array Float) (b : Budgets) :
    observeShared dx dt old b = observe dx dt old b := by
  unfold observeShared
  have h : eulerStepArray dx dt = uniformBurgersFirstOrder dx dt :=
    funext (eulerStepArray_eqGeneric dx dt)
  rw [← h]
  rfl

private theorem sharedExactTrajectory_refines {n : ℕ} [NeZero n] (dx : ℝ)
    (dt : ℕ → ℝ) (initial : Fin n → ℝ) (k : ℕ) :
    Represents (sharedExactTrajectory dx dt (Array.ofFn initial) k)
      (exactTrajectory dx dt initial k) := by
  induction k with
  | zero => exact represents_ofFn initial
  | succ k ih =>
    have h : eulerStepArray dx (dt k) = uniformBurgersFirstOrder dx (dt k) :=
      funext (eulerStepArray_eqGeneric dx (dt k))
    rw [sharedExactTrajectory, ← h, ← ssprk3StepArray_eqTableau]
    exact ssprk3StepArray_refines dx (dt k) ih

/-- Transport accepted trace observations and prefix bounds to the shared SSPRK3 tableau. -/
theorem checkTrace_shared_sound {dx radius : Float} {initial : Array Float} {count : ℕ}
    {coefficients : Array UInt64} {steps : Array Step} {bounds : List ℚ}
    (accepted : checkTrace dx radius initial count coefficients steps = some bounds) :
    ∃ x A : ℚ, value dx = some x ∧ value radius = some A ∧
      0 < x ∧ 0 ≤ A ∧ 0 < count ∧ steps.size = count ∧ coefficients = coefficientWords ∧
      ∃ npos : NeZero initial.size,
        letI := npos
        ∃ (U : ℕ → Fin initial.size → ℝ) (T : ℕ → ℚ),
          (∀ k < steps.size, value steps[k]!.dt = some (T k) ∧
            (0 ≤ T k ∧ 4 * A * T k ≤ x) ∧
            stepOK dx x A initial.size (inputAt initial steps k) steps[k]! = true ∧
            steps[k]! = observeShared dx steps[k]!.dt (inputAt initial steps k) steps[k]!.budget) ∧
          ∀ k ≤ steps.size, ∃ (qs : Array ℚ) (b : ℚ) (V : Fin initial.size → ℝ),
            (inputAt initial steps k).mapM value = some qs ∧
            Represents (qs.map fun q : ℚ => (q : ℝ)) (U k) ∧
            Represents (sharedExactTrajectory (x : ℝ) (fun j => (T j : ℝ)) (Array.ofFn (U 0)) k) V ∧
            bounds[k]? = some b ∧
            (b : ℝ) = (initial.size : ℝ) * (x : ℝ) *
              ∑ j ∈ Finset.range k, (localBudget A steps[j]!.budget : ℝ) ∧
            V ∈ Box initial.size (A : ℝ) ∧
            (x : ℝ) * l1Distance (U k) V ≤ (b : ℝ) ∧
            ∀ i : Fin initial.size, |U k i - V i| ≤ (b : ℝ) / (x : ℝ) := by
  obtain ⟨x, A, hx, hr, xpos, Apos, cpos, hc, hcoeff, hn, U, T, stages, prefixes⟩ :=
    checkTrace_sound accepted
  let _ := hn
  refine ⟨x, A, hx, hr, xpos, Apos, cpos, hc, hcoeff, hn, U, T, ?_, ?_⟩
  · intro k hk
    simpa only [observeShared_eq] using stages k hk
  · intro k hk
    obtain ⟨qs, b, dec, rep, bound, sum, box, weighted, cell⟩ := prefixes k hk
    exact ⟨qs, b, _, dec, rep, sharedExactTrajectory_refines _ _ _ _, bound, sum, box, weighted, cell⟩

end CFDLean.Exec.E1.SSPRK3
