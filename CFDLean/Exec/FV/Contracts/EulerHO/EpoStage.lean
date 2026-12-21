import CFDLean.Exec.FV.Contracts.EulerHO.CorrectedSamples
import CFDLean.Exec.FV.Contracts.EulerHO.CoordinateStencils
import CFDLean.Exec.FV.Contracts.EulerHO.NativeWeakBudget
import CFDLean.Exec.FV.Contracts.EulerHO.Options
import CFDLean.Exec.FV.Contracts.EulerHO.EpoOccurrences

/-! EPO subjects the actual Forward Euler and blend outputs to their inherited budgets. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Lean EulerBoundary
open E1.Interval
open scoped E1

structure EpoLedger (n : Nat) where
  ceiling : Option (Fin n → EntropyCeiling) := none
  visits : Array (Nat × Json) := #[]

def prepareEpoStage {q : Nat} {E : Type} (c : PhysicalConfig) (sites : PhysicalSites c.mesh q)
    (lift : Cells Float c.mesh.cells → Except String (PhysicalSamples NativeState q))
    (select : FaceModel → FaceSelector E) (integrate : FaceIntegration q)
    (weights : Array ℚ) (range : EpoRange c.mesh.cells) (ledger : EpoLedger c.mesh.cells) :
    NativeFacePreparation c (IntegratedFace c.mesh.cells q (InteriorNode E))
      (IntegratedFace c.mesh.cells q (BoundaryNode E)) (RadialSelection (q := q)) :=
  fun model label time u => do
    let raw ← (lift u).mapError fun reason => ⟨{ reason }, label, none, false⟩
    let corrected ← (correctPhysicalSamples c.gammaExact c.dimension weights u raw (range u)
      (fun i => ledger.ceiling.map (· i))).mapError fun problem => ⟨problem, label, none, false⟩
    let (inside, outside, _) ← preparePhysicalFaces c sites (fun _ => .ok corrected.applied)
      select integrate model label time u
    return (inside, outside, corrected)

def advanceEpoLedger {q : Nat} (c : PhysicalConfig) (weights : Array ℚ)
    (sites : PhysicalSites c.mesh q) (lobatto : Bool) (policy : Option EulerFace.SpeedPolicy)
    (dt : Float) (previous : EpoLedger c.mesh.cells) (stage : NativeForward c.mesh
      (IntegratedFace c.mesh.cells q (InteriorNode (Option PhysicalSpeedSelection)))
      (IntegratedFace c.mesh.cells q (BoundaryNode (Option PhysicalSpeedSelection))) (RadialSelection (q := q))) :
    Except StageFailure (EpoLedger c.mesh.cells) := do
  let fail (problem : FaceFailure) : StageFailure := ⟨problem, stage.label, none, false⟩
  let step ← (exactWord dt).mapError fail
  let native : NativeForward c.mesh (IntegratedFace c.mesh.cells q (InteriorNode (Option PhysicalSpeedSelection)))
      (IntegratedFace c.mesh.cells q (BoundaryNode (Option PhysicalSpeedSelection))) (PhysicalSamples NativeState q) :=
    ⟨stage.label, stage.time, stage.input, stage.inside, stage.outside, stage.rates, stage.output,
      stage.prepared.applied⟩
  let model := CartesianEuler.model c.gamma Float.abs Float.sqrt max (admissibleFloat c.gamma)
  let guard ← (checkEpoOccurrences c sites (physicalSpeed policy c.gammaExact model) lobatto weights
    stage.prepared.applied stage.inside stage.outside step).mapError fun (cell, problem) =>
      ⟨problem, stage.label, cell, false⟩
  let data ← (prepareWeakBudget c native).mapError fail
  let cache := weakBudgetCache data step weights
  let accepted ← (checkWeakMeans data cache.ceiling).mapError fun (cell, problem) =>
    ⟨problem, stage.label, some cell.val, false⟩
  let rows := (guard.zip accepted.toArray).map fun (cell, precision, bound) =>
    let occurrences := cell.occurrences.map fun row =>
      Json.mkObj [("node", toJson row.node.val), ("weight", toJson (toString row.multiplier)),
        ("half_rate", toJson (toString row.rate))]
    Json.mkObj [("subcell_margins", toJson (cell.margins.map toString)),
      ("subcell_occurrences", .arr occurrences),
      ("direct_boundary", toJson cell.directBoundary), ("pair_precision_bits", toJson cell.pairPrecision),
      ("precision_bits", toJson precision),
      ("budget_residual", boundsJson bound)]
  let exterior := stage.outside.toArray.map fun face => face.nodes.toArray.map fun node =>
    match boundaryTransfer c.gamma face.geometry.area node.owner node.realized.coefficient node.realized.resolved with
    | .exterior state => toJson (nativeWords state)
    | .prescribed _ => .null
  let receipt := Json.mkObj [("cells", .arr rows), ("exterior_words", toJson exterior)]
  return ⟨some cache.ceiling, previous.visits.push (stage.label, receipt)⟩

def blendEpoLedger (c : PhysicalConfig) (method : FV1D.TimeIntegrator)
    (label : Nat) (_a : Float) (left : Cells Float c.mesh.cells × EpoLedger c.mesh.cells)
    (_b : Float) (right : Cells Float c.mesh.cells × EpoLedger c.mesh.cells)
    (output : Cells Float c.mesh.cells) : Except StageFailure (EpoLedger c.mesh.cells) := do
  let fail (reason : String) : StageFailure := ⟨{ reason }, label, none, false⟩
  let tab := stageTableau (α := ℚ) method
  let id ← if h : label < tab.count then pure (⟨label, h⟩ : Fin tab.count)
    else throw (fail "invalid-epo-blend-label")
  let .blend a _ b _ := tab.instruction id | throw (fail "invalid-epo-blend-label")
  unless 0 ≤ a && 0 ≤ b && a+b == 1 do throw (fail "invalid-epo-blend-weights")
  let l ← (decodedCells left.1).mapError (fun p => fail p.reason)
  let r ← (decodedCells right.1).mapError (fun p => fail p.reason)
  let new ← (decodedCells output).mapError (fun p => fail p.reason)
  let input (means : Cells ℚ c.mesh.cells) (ledger : EpoLedger c.mesh.cells)
      (i : Fin c.mesh.cells) (p : Nat) : Eval p :=
    match ledger.ceiling with
    | none => stateEntropy p (epoLogTerms p) c.gammaExact means[i]
    | some budget => (budget i).evaluate p
  let budget (i : Fin c.mesh.cells) : EntropyCeiling :=
    ⟨fun p => (⟨round p a a⟩ : Eval p) * input l left.2 i p +
      (⟨round p b b⟩ : Eval p) * input r right.2 i p⟩
  let mut receipt := #[]
  for i in List.finRange c.mesh.cells do
    let checked ← (checkNonpositive ⟨fun p =>
      stateEntropy p (epoLogTerms p) c.gammaExact new[i] - (budget i).evaluate p⟩).mapError fun problem =>
      ⟨problem, label, some i.val, false⟩
    receipt := receipt.push (Json.mkObj [("precision_bits", toJson checked.precision),
      ("budget_residual", boundsJson checked.box)])
  let rows := right.2.visits ++ left.2.visits.filter (fun (id, _) =>
    !right.2.visits.any (fun (other, _) => id == other))
  return ⟨some budget, rows.push (label, .arr receipt)⟩

end CFDLean.Exec.FV.Contracts.EulerHO
