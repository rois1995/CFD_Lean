import CFDLean.Exec.FV.Contracts.EulerHO.CorrectionSearch
import CFDLean.Exec.FV.Contracts.EulerHO.NativeSampleMoment

/-! The radial trial checks the actual scaled binary64 sample words. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open EulerBoundary
open E1.Interval

/-- Use the certified cached logarithm profiles at the first two precision levels. -/
def epoLogTerms (precision : Nat) : Nat :=
  if precision == 160 then 64 else if precision == 320 then 128 else precision / 2

structure EntropyCeiling where
  evaluate : (precision : Nat) → Eval precision

structure Nonpositive (residual : EntropyCeiling) where
  precision : Nat
  box : E1.Interval.Dyadic
  binding : (residual.evaluate precision).result = .ok box
  nonpositive : box.hi ≤ 0

def checkNonpositive (residual : EntropyCeiling) : Except FaceFailure (Nonpositive residual) := do
  for p in [160, 320, 640, 1024] do
    match hb : (residual.evaluate p).result with
    | .error _ => pure ()
    | .ok box =>
      if h : box.hi ≤ 0 then return ⟨p, box, hb, h⟩
      else if 0 < box.lo then throw { reason := "entropy-budget-exceeded" }
  throw { reason := "interval-inconclusive-entropy-budget" }

theorem Nonpositive.sound {residual : EntropyCeiling} {value : ℝ} (checked : Nonpositive residual)
    (encloses : ∀ p, (residual.evaluate p).Fits value) : value ≤ 0 := by
  have fit := encloses checked.precision
  rw [Eval.Fits, checked.binding] at fit
  exact (show checked.box.Contains value from fit).2.trans (by exact_mod_cast checked.nonpositive)

structure CoordinateRange where
  lower : CartesianEuler.State ℚ
  upper : CartesianEuler.State ℚ

def CoordinateRange.contains (range : CoordinateRange) (u : CartesianEuler.State ℚ) : Bool :=
  (List.finRange 4).all fun k => range.lower[k] ≤ u[k] && u[k] ≤ range.upper[k]

/-- Realized neighboring cell averages and their local distances from the owner. -/
structure CoordinateStencil where
  left : Option (ℚ × CartesianEuler.State ℚ)
  right : Option (ℚ × CartesianEuler.State ℚ)
  width : ℚ

def CoordinateStencil.padding (line : CoordinateStencil) (mean : CartesianEuler.State ℚ) :
    CartesianEuler.State ℚ :=
  match line.left, line.right with
  | some (backward, left), some (forward, right) =>
    Vector.ofFn fun k => |line.width * ((right[k] - mean[k]) / forward -
      (mean[k] - left[k]) / backward)|
  | _, _ => Vector.replicate 4 0

def CoordinateRange.fromStencils (gamma : ℚ) (u : CartesianEuler.State ℚ)
    (lines : Array CoordinateStencil) (additional : Array (CartesianEuler.State ℚ) := #[]) :
    Except FaceFailure CoordinateRange := do
  unless admissibleQ gamma u.get do throw { reason := "infeasible-epo-mean" }
  let valid := fun (distance, value) => (0 : ℚ) < distance && admissibleQ gamma value.get
  unless lines.all (fun line =>
      0 < line.width && line.left.all valid && line.right.all valid) do
    throw { reason := "invalid-epo-coordinate-stencil" }
  unless additional.all (fun value => admissibleQ gamma value.get) do
    throw { reason := "invalid-epo-coordinate-stencil" }
  let neighbors := additional ++ lines.flatMap (fun line =>
    (line.left.toArray ++ line.right.toArray).map Prod.snd)
  let lower := neighbors.foldl (Vector.zipWith min) u
  let upper := neighbors.foldl (Vector.zipWith max) u
  let pad := lines.foldl (fun saved line => Vector.zipWith max saved (line.padding u)) (Vector.replicate 4 0)
  return ⟨Vector.zipWith (· - ·) lower pad, Vector.zipWith (· + ·) upper pad⟩

private abbrev Groups := Array (HighOrderNative.Samples (CartesianEuler.State Float))

private def scaledGroups (mean : CartesianEuler.State Float) (factor : Float) (raw : Groups) : Groups :=
  let sample (u : CartesianEuler.State Float) :=
    Vector.zipWith (fun m x => HighOrderSamples.scaleSample m factor x) mean u
  raw.map fun g => ⟨sample g.left, g.middle.map sample, sample g.right⟩

structure RadialTrial where
  groups : Groups
  margin : Option (Nat × E1.Interval.Dyadic)

def normalizedZeroEntropy (gamma : ℚ) (u : CartesianEuler.State ℚ) : Bool :=
  u[0] == 1 && Mesh2D.Euler.pressure gamma u.get == 1

theorem normalizedZeroEntropy_sound (gamma : ℚ) (u : CartesianEuler.State ℚ)
    (test : normalizedZeroEntropy gamma u = true) :
    Multidimensional.physicalEulerEntropy gamma (EulerFace.castState u.get) = 0 := by
  obtain ⟨rho, pressure⟩ : u[0] = 1 ∧ Mesh2D.Euler.pressure gamma u.get = 1 := by
    simpa [normalizedZeroEntropy] using test
  have realRho : EulerFace.castState u.get 0 = 1 := by
    change (u[0] : ℝ) = 1
    simp [rho]
  have realPressure : Mesh2D.Euler.pressure (gamma : ℝ) (EulerFace.castState u.get) = 1 := by
    have cast : ((Mesh2D.Euler.pressure gamma u.get : ℚ) : ℝ) =
        Mesh2D.Euler.pressure (gamma : ℝ) (EulerFace.castState u.get) := by
      simp [Mesh2D.Euler.pressure, EulerFace.castState]
    rw [← cast, pressure]
    norm_num
  simp [Multidimensional.physicalEulerEntropy, realRho, realPressure]

private def checkRadialTrial (gamma : ℚ) (mean : CartesianEuler.State ℚ) (weights : Array ℚ)
    (range : CoordinateRange) (budget : Option EntropyCeiling) (groups : Groups) : Except FaceFailure RadialTrial := do
  let input ← ReconstructionBudgetInput.ofGroups mean weights groups
  let points := input.samples
  unless points.toArray.all (fun u => admissibleQ gamma u.get) do throw { reason := "inadmissible-epo-node" }
  unless points.toArray.all range.contains do throw { reason := "epo-coordinate-range" }
  let zero := points.toArray.all (normalizedZeroEntropy gamma)
  let margin ← budget.mapM fun target => do
    let bound ← checkNonpositive ⟨fun p =>
      let average := if zero then (0 : Eval p)
        else (evaluateSampleEntropy p (epoLogTerms p) gamma mean weights.toVector points).averagedEntropy
      average - target.evaluate p⟩
    return (bound.precision, bound.box)
  return ⟨groups, margin⟩

/-- Fail at the mean before examining the raw reconstructed nodes. -/
def selectRadialWith (gamma : ℚ) (mean : CartesianEuler.State Float) (weights : Array ℚ)
    (range : CoordinateRange) (budget : Option EntropyCeiling) (raw : Groups) :
    Except FaceFailure (CheckedFactor (fun _ => RadialTrial) × Array (FactorTrial FaceFailure)) := do
  let exact ← CartesianEuler.pack <$> exactState mean
  unless (recordedSampleValues raw).all (fun u => u.toArray.all Float.isFinite) do
    throw { reason := "nonfinite-epo-raw-sample" }
  unless admissibleQ gamma exact.get && range.contains exact do throw { reason := "infeasible-epo-mean" }
  unless weights.all (fun w => 0 ≤ w) && weights.foldl (· + ·) 0 == 1 do
    throw { reason := "invalid-entropy-sample-weights" }
  let input ← ReconstructionBudgetInput.ofGroups exact weights raw
  unless input.withinMomentBound do throw { reason := "reconstruction-moment-mismatch" }
  let groups := raw.map fun g => ⟨mean, g.middle.map (fun _ => mean), mean⟩
  let trial := checkRadialTrial gamma exact weights range budget
  let zero ← trial groups
  let (selected, trials) := selectFactor (fun t => do
    let factor := physicalFloat t
    unless E1.value factor == some t do throw { reason := "invalid-epo-factor-word" }
    trial (if t == 1 then raw else scaledGroups mean factor raw)) zero
  let applied ← ReconstructionBudgetInput.ofGroups exact weights selected.receipt.groups
  unless applied.withinMomentBound do throw { reason := "reconstruction-moment-mismatch" }
  return (selected, trials)

def selectRadial (gamma : ℚ) (mean : CartesianEuler.State Float) (weights : Array ℚ)
    (range : CoordinateRange) (budget : EntropyCeiling) (raw : Groups) :
    Except FaceFailure (CheckedFactor (fun _ => RadialTrial) × Array (FactorTrial FaceFailure)) :=
  selectRadialWith gamma mean weights range (some budget) raw

end CFDLean.Exec.FV.Contracts.EulerHO
