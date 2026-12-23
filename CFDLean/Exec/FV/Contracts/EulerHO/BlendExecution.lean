import CFDLean.Exec.FV.Contracts.EulerHO.EpoStage
import CFDLean.Exec.FV.Contracts.EulerHO.NativeFaceBlend

/-! Prepare both candidates with the same boundary evaluation and apply one transfer per face. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Lean EulerBoundary
open Mesh2D (Values)

private abbrev ChosenSpeed := Option PhysicalSpeedSelection

def piecewiseConstantSamples {q n : Nat} (dimension : Nat) (lobatto : Bool) (u : Cells Float n) :
    PhysicalSamples NativeState q :=
  let column := u.toArray.map fun mean =>
    Vector.replicate q (⟨mean, if lobatto then some mean else none, mean⟩ : HighOrderNative.Samples NativeState)
  ⟨column, if dimension == 2 then column else #[]⟩

private def selectedFace {n q : Nat} {Record : Type} (high low : IntegratedFace n q Record)
    (transfer : NativeState) : IntegratedFace n q Record :=
  { high with transfer, rate := max high.rate low.rate }

private def wordsJson (state : NativeState) : Json := toJson (nativeWords state)

private def observation (c : PhysicalConfig)
    (choice : FaceFactorSelection c.mesh.inside c.mesh.outside FaceFailure (BlendTrial c))
    (low high used : BlendTransfers c Float) : Json :=
  let row (t : ℚ) (l h v : NativeState) :=
    Json.mkObj [("factor", toJson (toString t)), ("low_words", wordsJson l),
      ("high_words", wordsJson h), ("applied_words", wordsJson v)]
  let interior := List.finRange c.mesh.inside |>.toArray.map fun f =>
    row (choice.factors.get (.inl f)) low.inside[f] high.inside[f] used.inside[f]
  let boundary := List.finRange c.mesh.outside |>.toArray.map fun f =>
    row (choice.factors.get (.inr f)) low.outside[f] high.outside[f] used.outside[f]
  let probes := choice.probes.map fun probe =>
    let (kind, id) := match probe.face with
      | .inl id => ("interior", id.val)
      | .inr id => ("boundary", id.val)
    Json.mkObj [("kind", toJson kind), ("face", toJson id), ("trials", .arr (probe.trials.map fun t =>
      Json.mkObj [("factor", toJson (toString t.value)), ("refusal", toJson (t.failure.map (·.reason)))]))]
  let bounds := choice.full.margins.toArray.map fun item => match item with
    | .identity => Json.mkObj [("kind", toJson "identity")]
    | .enclosure bits box => Json.mkObj [("kind", toJson "interval"), ("precision_bits", toJson bits),
      ("residual", boundsJson box)]
  Json.mkObj [("high_refusal", toJson (choice.highFailure.map (·.reason))),
    ("interior", .arr interior), ("boundary", .arr boundary), ("probes", .arr probes),
    ("local_comparison", .arr bounds), ("candidate_words", statesJson choice.full.newState)]

def prepareBlendStage {q : Nat} (c : PhysicalConfig) (sites : PhysicalSites c.mesh q)
    (lift : Cells Float c.mesh.cells → Except String (PhysicalSamples NativeState q))
    (select : FaceModel → FaceSelector ChosenSpeed) (integrate : FaceIntegration q)
    (weights : Array ℚ) (lobatto : Bool) (dt : Option Float) (recordMeanRefusal : Bool := false) :
    NativeFacePreparation c (IntegratedFace c.mesh.cells q (InteriorNode ChosenSpeed))
      (IntegratedFace c.mesh.cells q (BoundaryNode ChosenSpeed)) (RadialSelection (q := q)) :=
  fun model label time u => do
    let fail (problem : FaceFailure) : StageFailure := ⟨problem, label, none, false⟩
    let checkedLift (means : Cells Float c.mesh.cells) := do
      let samples ← lift means
      unless weights.all (fun w => 0 < w) && weights.foldl (· + ·) 0 == 1 do
        throw "invalid-entropy-sample-weights"
      for i in List.finRange c.mesh.cells do
        let some columns := samples.columns[i.val]? | throw "missing-sample-column"
        let rows := samples.rows[i.val]?.map (·.toArray) |>.getD #[]
        let input ← (do
          let mean ← CartesianEuler.pack <$> exactState means[i]
          ReconstructionBudgetInput.ofGroups mean weights (columns.toArray ++ rows)
          ).mapError FaceFailure.reason
        unless input.withinMomentBound do throw "reconstruction-moment-mismatch"
      return samples
    let (highInside, highOutside, highSamples) ←
      (preparePhysicalFaces c sites checkedLift select integrate model label time u).mapError (·.inPass .high)
    let lowLift := pure ∘ piecewiseConstantSamples (q := q) c.dimension lobatto
    let (lowInside, lowOutside, lowSamples) ←
      (preparePhysicalFaces c sites lowLift select integrate model label time u).mapError (·.inPass .low)
    let high : BlendTransfers c Float := ⟨highInside.map (·.transfer), highOutside.map (·.transfer)⟩
    let low : BlendTransfers c Float := ⟨lowInside.map (·.transfer), lowOutside.map (·.transfer)⟩
    let applied (transfer : BlendTransfers c Float) :
        Values (IntegratedFace c.mesh.cells q (InteriorNode ChosenSpeed)) c.mesh.inside ×
        Values (IntegratedFace c.mesh.cells q (BoundaryNode ChosenSpeed)) c.mesh.outside :=
      (Vector.ofFn fun f => selectedFace highInside[f] lowInside[f] transfer.inside[f],
        Vector.ofFn fun f => selectedFace highOutside[f] lowOutside[f] transfer.outside[f])
    let some step := dt
      | let (inside, outside) := applied high
        return (inside, outside, ⟨highSamples, highSamples, #[], none⟩)
    let stepExact ← (exactWord step).mapError fail
    let output := Fixed2D.advanceFromTransfers c.mesh.native c.mesh.nativeTopology model 1 step u low.inside low.outside
    let data ← (prepareWeakBudget c u output lowInside lowOutside lowSamples
      (record := recordMeanRefusal)).mapError fail
    let lowBudget := weakBudgetCache data stepExact weights
    let checked := if recordMeanRefusal then checkWeakMeansRecorded data lowBudget.ceiling
      else checkWeakMeans data lowBudget.ceiling
    let baseline ← checked.mapError fun (cell, problem) =>
      let reason := if problem.reason.startsWith "interval-inconclusive" then problem.reason ++ "-blend-low-order"
        else "blend-low-order-" ++ problem.reason
      let detailed := if recordMeanRefusal then
        withWeakMeanRefusal data .classicLow step time weights u output
          lowInside lowOutside lowSamples cell (lowBudget.retainConstructionErrors problem)
        else problem
      ⟨{ detailed with reason }, label, some cell.val, false⟩
    let selected ← (chooseBlendTransfers c step u low high (pure ())).mapError fail
    let transfers := blendTransfers selected.factors low high
    let (inside, outside) := applied transfers
    let receipt := (observation c selected low high transfers).setObjVal! "low_state_words" (statesJson output)
    let globalFallback := selected.highFailure.isSome
    let receipt := receipt.setObjVal! "global_fallback_comparison" (Json.mkObj [
      ("selected", toJson (if globalFallback then "first-order" else "high-order")),
      ("output_words", statesJson (if globalFallback then output else selected.full.newState))])
    let receipt := receipt.setObjVal! "low_budget"
      (.arr (baseline.toArray.map fun (p, box) =>
        Json.mkObj [("precision_bits", toJson p), ("residual", boundsJson box)]))
    return (inside, outside, ⟨highSamples, highSamples, #[], some receipt⟩)

end CFDLean.Exec.FV.Contracts.EulerHO
