import CFDLean.Exec.E1.LimiterChecker
import CFDLean.Exec.FV.SpatialCompatibility
import CFDLean.Exec.FV.IndexedPeriodicFE

namespace CFDLean.Exec.E1.E1M

open CFDLean.Exec CFDLean.Exec.FV1D.Compatibility

/-- Uniform periodic Burgers with the shared limiter reconstruction and Forward Euler schedule. -/
def sharedLimiterStep {α : Type} [Scalar α] [ScalarSign α] (L : Limiter)
    (dx dt : α) (u : Array α) : Array α :=
  runLegacySchedule .forwardEuler (uniformBurgersMUSCL (limiterSlope L) dx dt) axpby u

/-- Evaluate each reconstructed trace and face transfer once for the shared step. -/
private def sharedLimiterStepIndexed {α : Type} [Scalar α] [ScalarSign α] (L : Limiter)
    (dx dt : α) (u : Array α) : Array α :=
  let width (_ : Fin u.size) := dx
  let model : FV.Model α α α := legacyBurgers
  let coordinates := FV.scalarComponents α
  let reconstruct := FV.Internal.muscl1D .uniformBurgers (limiterSlope L)
  let stencil i := #[prevIdx i, i, nextIdx i]
  FV.Periodic1D.advanceIndexedArray .uniformBurgers width 0 model coordinates reconstruct stencil
    Scalar.half 0 dt (fun i => u[i])

@[csimp] theorem sharedLimiterStep_compiled : @sharedLimiterStep = @sharedLimiterStepIndexed := by
  funext α scalar sign L dx dt u
  simp only [sharedLimiterStep, runLegacySchedule, runAutonomous_fe, uniformBurgersMUSCL]
  unfold sharedLimiterStepIndexed
  rw [FV.Periodic1D.advanceIndexedArray_eq]

/-- Check the binary64 observation against the shared Float and rational limiter steps. -/
def checkSharedLimiterStep (L : Limiter) (dx dt : Float) (old observed : Array Float)
    (budget : ℚ) : Bool :=
  match value dx, value dt, old.mapM value with
  | some x, some t, some qs =>
    decide (0 < old.size ∧ 0 < x ∧ 0 ≤ t ∧ 0 ≤ budget) &&
      decide (observed.map Float.toBits = (sharedLimiterStep L dx dt old).map Float.toBits) &&
      compareCells budget observed (sharedLimiterStep L x t qs)
  | _, _, _ => false

theorem sharedLimiterStep_eq {α : Type} [Scalar α] [ScalarSign α] (L : Limiter)
    (dx dt : α) (u : Array α) : sharedLimiterStep L dx dt u = limiterEulerStepArray L dx dt u := by
  simp only [sharedLimiterStep, runLegacySchedule, runAutonomous_fe, limiterEulerStepArray_eqGeneric]

private theorem cast_musclTrace {n : Nat} (L : Limiter) (dx : ℚ) (u : Fin n → ℚ)
    (i : Fin n) (side : Bool) :
    ((FV.Internal.muscl1D (width := fun _ => dx) (unitArea := 0) .uniformBurgers
      (limiterSlope L) u i (i, side) : ℚ) : ℝ) =
      FV.Internal.muscl1D (width := fun _ => (dx : ℝ)) (unitArea := 0) .uniformBurgers
        (limiterSlope L) (fun j => (u j : ℝ)) i (i, side) := by
  have two : ((Scalar.two : ℚ) : ℝ) = (Scalar.two : ℝ) := by
    change ((2 : ℚ) : ℝ) = 2
    norm_num
  cases side <;> simp [FV.Internal.muscl1D, FV.Internal.ArithmeticProfile.unscaledDifferences,
    cast_limiterSlope, two]

/-- Casting the shared rational stage commutes with the shared real reconstruction and update. -/
theorem cast_sharedLimiterStep (L : Limiter) (dx dt : ℚ) (u : Array ℚ) :
    (sharedLimiterStep L dx dt u).map (fun q : ℚ => (q : ℝ)) =
      sharedLimiterStep L (dx : ℝ) (dt : ℝ) (u.map fun q : ℚ => (q : ℝ)) := by
  apply Array.ext (by simp [sharedLimiterStep, runLegacySchedule, uniformBurgersMUSCL])
  intro i hi hj
  simp [sharedLimiterStep, runLegacySchedule, uniformBurgersMUSCL, uniformBurgersCell_eq,
    nextOfPrevious, cast_rusanov, cast_musclTrace, nextIdx, prevIdx]

theorem checkSharedLimiterStep_eq (L : Limiter) (dx dt : Float) (old observed : Array Float)
    (budget : ℚ) :
    checkSharedLimiterStep L dx dt old observed budget = checkLimiterStep L dx dt old observed budget := by
  cases hx : value dx <;> cases ht : value dt <;> cases hu : old.mapM value <;>
    simp [checkSharedLimiterStep, checkLimiterStep, sharedLimiterStep_eq, hx, ht, hu]

/-- Accepted shared observations meet the exact-real per-cell limiter budget. -/
theorem checkSharedLimiterStep_sound {L : Limiter} {dx dt : Float} {old observed : Array Float}
    {budget : ℚ} (accepted : checkSharedLimiterStep L dx dt old observed budget = true) :
    ∃ (x t : ℚ) (qs : Array ℚ),
      value dx = some x ∧ value dt = some t ∧ old.mapM value = some qs ∧
      (0 < old.size ∧ 0 < x ∧ 0 ≤ t ∧ 0 ≤ budget) ∧ observed.size = old.size ∧
      observed = sharedLimiterStep L dx dt old ∧
      ∀ i : Fin old.size, ∃ (q : ℚ) (r : ℝ),
        observed[i.val]?.bind value = some q ∧
        (sharedLimiterStep L (x : ℝ) (t : ℝ) (qs.map fun y : ℚ => (y : ℝ)))[i.val]? = some r ∧
        |(q : ℝ) - r| ≤ (budget : ℝ) := by
  cases hx : value dx with
  | none => simp [checkSharedLimiterStep, hx] at accepted
  | some x =>
    cases ht : value dt with
    | none => simp [checkSharedLimiterStep, hx, ht] at accepted
    | some t =>
      cases hu : old.mapM value with
      | none => simp [checkSharedLimiterStep, hx, ht, hu] at accepted
      | some qs =>
        simp only [checkSharedLimiterStep, hx, ht, hu, Bool.and_eq_true, decide_eq_true_eq] at accepted
        obtain ⟨⟨domain, words⟩, comparison⟩ := accepted
        have output := (Array.map_inj_right (fun _ _ h => toBits_injective h)).mp words
        have size : observed.size = old.size := by
          simp [output, sharedLimiterStep, runLegacySchedule, uniformBurgersMUSCL]
        obtain ⟨referenceSize, cells⟩ := compareCells_sound comparison
        refine ⟨x, t, qs, rfl, rfl, rfl, domain, size, output, fun i => ?_⟩
        let reference := sharedLimiterStep L x t qs
        let j : Fin reference.size := ⟨i.val, (referenceSize.symm.trans size).symm ▸ i.isLt⟩
        obtain ⟨q, observedValue, error⟩ := cells j
        refine ⟨q, (reference[j] : ℝ), observedValue, ?_, error⟩
        rw [← cast_sharedLimiterStep]
        simp [reference, j]

end CFDLean.Exec.E1.E1M
