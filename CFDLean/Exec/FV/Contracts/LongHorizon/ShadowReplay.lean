import CFDLean.Exec.FV.Contracts.LongHorizon.BurgersLineReplay
import CFDLean.Exec.FV.Contracts.LongHorizon.ShadowStages

/-! Compare saved native Burgers states to one inherited scalar shadow. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open CFDLean.Exec.E1
open CFDLean.Exec.E1.Interval

structure ShadowComparison where
  steps : Array (ArithmeticStep Unit)
  radius : ℚ
  maxDefect : ℚ
  deriving Inhabited

private def shadowFailure (rejection : Shadow.Rejection) : ArithmeticRefusal :=
  match rejection.reason with
  | .norm => ⟨.invalid, "unsupported-norm", none⟩
  | .native .resourceLimit => ⟨.resource, "arithmetic-resource-cap", none⟩
  | .native .cflCap => ⟨.numerical, "shadow-cfl", none⟩
  | .native .errorBudget => ⟨.inconclusive, "interval-inconclusive", none⟩
  | .native .contractionDomain => ⟨.inconclusive, "shadow-domain", none⟩
  | .native _ => ⟨.invalid, "shadow-evidence", none⟩
  | .interval error => ArithmeticRefusal.interval error

private def widenDiscrepancy (bounds : Bounds) (radius : ℚ) : Bounds :=
  ⟨max 0 (bounds.lower - radius), bounds.upper + radius⟩

theorem widenDiscrepancy_sound {bounds : Bounds} {localError wholeError : ℝ} {radius : ℚ}
    (locally : bounds.Contains localError) (nearby : |wholeError - localError| ≤ (radius : ℝ))
    (nonnegative : 0 ≤ wholeError) :
    (widenDiscrepancy bounds radius).Contains wholeError := by
  obtain ⟨errorBelow, errorAbove⟩ := abs_le.mp nearby
  refine ⟨?_, ?_⟩
  · simp only [widenDiscrepancy, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, max_le_iff]
    exact ⟨nonnegative, by linarith only [locally.1, errorBelow]⟩
  · simp only [widenDiscrepancy, Rat.cast_add]
    linarith only [locally.2, errorAbove]

private def transferRadius (dx radius : ℚ) (slot : Nat) (localReport : ArithmeticSlot) :
    Except ArithmeticRefusal ArithmeticSlot := do
  let componentRadius := radius / dx
  let localBounds := localReport.bounds
  let bounds : FrameBounds := ⟨localBounds.width + 2 * componentRadius,
    widenDiscrepancy localBounds.weightedL1 radius, widenDiscrepancy localBounds.componentError componentRadius⟩
  match frameDecision bounds with
  | .accepted => return { localReport with bounds }
  | .rejected => throw ⟨.numerical, "error-budget-violated", some slot⟩
  | .inconclusive => throw ⟨.inconclusive, "interval-inconclusive", some slot⟩

private def shadowWitnesses (p : Nat) (dx : ℚ) (genesis : Array ℤ)
    (observations : Array Multidimensional.ObservedStep) : Except ArithmeticRefusal (Array Shadow.Step) := do
  let mut center := genesis
  let mut saved : Array Shadow.Step := #[]
  for obs in observations do
    let dt ← (decode obs.timestep).mapError ArithmeticRefusal.interval
    let next ← (Shadow.produce p .ssprk3 dx dt center).mapError ArithmeticRefusal.interval
    saved := saved.push ⟨⟨obs.timestep, obs.slots.toArray.extract 1 6⟩, next⟩
    center := next
  return saved

/-- Use the established shadow checker to inherit each radius, and qualify
the whole SSPRK3 frame using the contraction of the component stages. -/
def checkBurgersShadow (p : Nat) (dxWord : Float) (initial : Array Float)
    (observations : Array Multidimensional.ObservedStep) : Except ArithmeticRefusal ShadowComparison := do
  let dx ← (decode dxWord).mapError ArithmeticRefusal.interval
  unless 0 < dx do throw ⟨.invalid, "geometry", none⟩
  let decoded ← (initial.mapM decode).mapError ArithmeticRefusal.interval
  let a := decoded.foldl (fun r q => max r |q|) 0
  let genesis := decoded.map (Shadow.floorPoint p)
  let saved ← shadowWitnesses p dx genesis observations
  let checked ← (Shadow.check .ssprk3 p .weightedL1 dxWord Multidimensional.budgets.weightedL1
    SSPRK3.coefficientWords initial genesis saved).mapError shadowFailure
  let prefixes := checked.reports.toArray
  unless prefixes.size == observations.size do throw ⟨.invalid, "shadow-evidence", none⟩
  let mut results := #[]
  let mut maxDefect : ℚ := 0
  let mut prior := checked.initialReport.radius
  let mut current := genesis
  for (obs, (next, step)) in observations.zip (prefixes.zip saved) do
    let state := current.map fun point => Multidimensional.constant p (Shadow.decodePoint p point)
    let localResult ← (BurgersLineReplay.mk .firstOrder dx 0).check state obs
    let slots ← localResult.slots.mapIdxM (transferRadius dx prior)
    let cfl := max localResult.cflUpper (a * localResult.dt / dx)
    results := results.push (⟨localResult.dt, (), slots, cfl, none, none⟩ : ArithmeticStep Unit)
    maxDefect := max maxDefect next.defect
    prior := next.radius
    current := step.center
  return ⟨results, prior, maxDefect⟩

/-- A successful installed shadow replay used the old proven weighted
checker on the original native genesis and the ordered saved stages. -/
theorem burgersLineShadowSegments_sound (p : Nat) (dxWord : Float) (initial : Array Float)
    (observations : Array Multidimensional.ObservedStep) {out : ShadowComparison}
    (accepted : checkBurgersShadow p dxWord initial observations = .ok out) :
    ∃ (dx : ℚ) (values : Array ℚ) (saved : Array Shadow.Step), E1.value dxWord = some dx ∧
      shadowWitnesses p dx (values.map (Shadow.floorPoint p)) observations = .ok saved ∧
      ∃ checked : Shadow.Checked .ssprk3 p dxWord Multidimensional.budgets.weightedL1 initial
          (values.map (Shadow.floorPoint p)) saved.toList,
        Shadow.check .ssprk3 p .weightedL1 dxWord Multidimensional.budgets.weightedL1
          SSPRK3.coefficientWords initial (values.map (Shadow.floorPoint p)) saved = .ok checked := by
  cases hWidth : decode dxWord with
  | error problem => simp [checkBurgersShadow, hWidth, Except.mapError, bind, Except.bind] at accepted
  | ok dx =>
    by_cases positive : 0 < dx
    · cases hInitial : initial.mapM decode with
      | error problem => simp [checkBurgersShadow, hWidth, positive, hInitial, Except.mapError, bind, Except.bind] at accepted
      | ok values =>
        let genesis := values.map (Shadow.floorPoint p)
        cases hSaved : shadowWitnesses p dx genesis observations with
        | error problem =>
          simp [checkBurgersShadow, hWidth, positive, hInitial, genesis, hSaved, Except.mapError,
            bind, Except.bind] at accepted
        | ok saved =>
          cases hChecked : Shadow.check .ssprk3 p .weightedL1 dxWord Multidimensional.budgets.weightedL1
              SSPRK3.coefficientWords initial genesis saved with
          | error problem =>
            simp [checkBurgersShadow, hWidth, positive, hInitial, genesis, hSaved, hChecked,
              Except.mapError, bind, Except.bind] at accepted
          | ok checked =>
            exact ⟨dx, values, saved, decode_sound hWidth, hSaved, checked, hChecked⟩
    · simp [checkBurgersShadow, hWidth, positive, Except.mapError, bind, Except.bind, throw] at accepted

end CFDLean.Exec.FV.Contracts.LongHorizon
