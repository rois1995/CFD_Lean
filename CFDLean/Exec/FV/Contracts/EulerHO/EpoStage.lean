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
  ceiling : Option (Fin n → InheritedEntropyBudget) := none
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
      (IntegratedFace c.mesh.cells q (BoundaryNode (Option PhysicalSpeedSelection))) (RadialSelection (q := q)))
    (recordMeanRefusal : Bool := false) : Except StageFailure (EpoLedger c.mesh.cells) := do
  let fail (problem : FaceFailure) : StageFailure := ⟨problem, stage.label, none, false⟩
  let step ← (exactWord dt).mapError fail
  let model := CartesianEuler.model c.gamma Float.abs Float.sqrt max (admissibleFloat c.gamma)
  let speedPolicy := policy.elim "legacy-endpoints" (·.name)
  let guard ← (checkEpoOccurrences c sites (physicalSpeed policy c.gammaExact model) lobatto weights
    stage.prepared.applied stage.inside stage.outside step speedPolicy).mapError fun (cell, problem) =>
      ⟨problem.atTime stage.time, stage.label, cell, false⟩
  let data ← (prepareWeakBudget c stage.input stage.output stage.inside stage.outside
    stage.prepared.applied (record := recordMeanRefusal)).mapError fail
  let checked := if recordMeanRefusal then checkWeakSeedEvidenceWithCacheRecorded data step weights
    else checkWeakSeedEvidenceWithCache data step weights
  let (cache, accepted) ← checked.mapError fun (cell, problem) =>
    let detailed := if recordMeanRefusal then
      withWeakMeanRefusal data .epoForward dt stage.time weights stage.input stage.output
        stage.inside stage.outside stage.prepared.applied cell problem
      else problem
    ⟨detailed, stage.label, some cell.val, false⟩
  let rows := (guard.zip accepted.toArray).map fun (cell, evidence) =>
    let occurrences := cell.occurrences.map fun row =>
      Json.mkObj [("node", toJson row.node.val), ("weight", toJson (toString row.multiplier)),
        ("half_rate", toJson (toString row.rate))]
    Json.mkObj [("subcell_margins", toJson (cell.margins.map toString)),
      ("subcell_occurrences", .arr occurrences),
      ("direct_boundary", toJson cell.directBoundary), ("pair_precision_bits", toJson cell.pairPrecision),
      ("precision_bits", toJson (if evidence.exactIdentity then none else some evidence.precision)),
      ("budget_residual", weakMeanResidualJson evidence)]
  let exterior := stage.outside.toArray.map fun face => face.nodes.toArray.map fun node =>
    match boundaryTransfer c.gamma face.geometry.area node.owner node.realized.coefficient node.realized.resolved with
    | .exterior state => toJson (nativeWords state)
    | .prescribed _ => .null
  let receipt := Json.mkObj [("cells", .arr rows), ("exterior_words", toJson exterior)]
  let inherited (i : Fin c.mesh.cells) : InheritedEntropyBudget :=
    ⟨cache.ceiling i, if accepted[i].exactIdentity then some data.output[i] else none⟩
  return ⟨some inherited, previous.visits.push (stage.label, receipt)⟩

def combineInheritedEntropy (a b : ℚ) (left right : InheritedEntropyBudget)
    (out : CartesianEuler.State ℚ) (sameOutput : Bool) : InheritedEntropyBudget :=
  ⟨⟨fun p => (⟨round p a a⟩ : Eval p) * left.ceiling.evaluate p +
    (⟨round p b b⟩ : Eval p) * right.ceiling.evaluate p⟩,
    if sameOutput && left.exactState == some out && right.exactState == some out then some out else none⟩

theorem combineInheritedEntropy_sound (gamma a b : ℚ) (left right : InheritedEntropyBudget)
    (out : CartesianEuler.State ℚ) (sameOutput : Bool) (vL vR : ℝ)
    (hL : left.Sound gamma vL) (hR : right.Sound gamma vR) (normalized : a + b = 1) :
    (combineInheritedEntropy a b left right out sameOutput).Sound gamma
      ((a : ℝ) * vL + (b : ℝ) * vR) := by
  refine ⟨fun p => Eval.fitsAdd (Eval.fitsMul (Eval.fitsConstant p a) (hL.1 p))
    (Eval.fitsMul (Eval.fitsConstant p b) (hR.1 p)), ?_⟩
  intro state same
  unfold combineInheritedEntropy at same
  dsimp only at same
  split at same
  · rename_i h
    obtain ⟨⟨_, exactL⟩, exactR⟩ : (sameOutput = true ∧ left.exactState = some out) ∧
        right.exactState = some out := by
      simpa only [Bool.and_eq_true, beq_iff_eq] using h
    cases same
    have coeff : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast normalized
    rw [hL.2 out exactL, hR.2 out exactR, ← add_mul, coeff, one_mul]
  · contradiction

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
      (i : Fin c.mesh.cells) : InheritedEntropyBudget :=
    match ledger.ceiling with
    | none => ⟨⟨fun p => stateEntropy p (epoLogTerms p) c.gammaExact means[i]⟩, some means[i]⟩
    | some budget => budget i
  let budget (i : Fin c.mesh.cells) : InheritedEntropyBudget :=
    combineInheritedEntropy a b (input l left.2 i) (input r right.2 i) new[i]
      (l[i] == new[i] && r[i] == new[i])
  let mut receipt := #[]
  for i in List.finRange c.mesh.cells do
    let inherited := budget i
    let (exact, residual) := entropyIdentityBranch (inherited.exactState == some new[i])
      ⟨fun p => stateEntropy p (epoLogTerms p) c.gammaExact new[i] - inherited.ceiling.evaluate p⟩
    let checked ← (checkNonpositive residual).mapError fun problem =>
      ⟨problem, label, some i.val, false⟩
    let row := if exact then weakMeanResidualJson ⟨checked.precision, checked.box, exact⟩
      else boundsJson checked.box
    receipt := receipt.push (Json.mkObj [
      ("precision_bits", toJson (if exact then none else some checked.precision)), ("budget_residual", row)])
  let rows := right.2.visits ++ left.2.visits.filter (fun (id, _) =>
    !right.2.visits.any (fun (other, _) => id == other))
  return ⟨some budget, rows.push (label, .arr receipt)⟩

end CFDLean.Exec.FV.Contracts.EulerHO
