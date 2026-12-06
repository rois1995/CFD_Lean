import CFDLean.Exec.E1.LimiterChecker
import CFDLean.Exec.FV.SpatialCompatibility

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
  (FV.Internal.advanceIndexedProfile .uniformBurgers width 0 model coordinates reconstruct stencil
    (FV.Internal.rusanovProfile .uniformBurgers model coordinates Scalar.half) 0 dt (fun i => u[i])).toArray

@[csimp] theorem sharedLimiterStep_compiled : @sharedLimiterStep = @sharedLimiterStepIndexed := by
  funext α scalar sign L dx dt u
  simp only [sharedLimiterStep, runLegacySchedule, runAutonomous_fe, uniformBurgersMUSCL]
  unfold sharedLimiterStepIndexed
  rw [← FV.Periodic1D.advanceIndexedProfile_get]
  apply Array.ext <;> simp [Vector.get]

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

/-- The shared rational reference uses the accepted E1M cast on the same limiter branches. -/
theorem cast_sharedLimiterStep (L : Limiter) (dx dt : ℚ) (u : Array ℚ) :
    (sharedLimiterStep L dx dt u).map (fun q : ℚ => (q : ℝ)) =
      sharedLimiterStep L (dx : ℝ) (dt : ℝ) (u.map fun q : ℚ => (q : ℝ)) := by
  simpa only [sharedLimiterStep_eq] using cast_limiterEulerStepArray L dx dt u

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
  rw [checkSharedLimiterStep_eq] at accepted
  simpa only [sharedLimiterStep_eq] using checkLimiterStep_sound accepted

end CFDLean.Exec.E1.E1M
