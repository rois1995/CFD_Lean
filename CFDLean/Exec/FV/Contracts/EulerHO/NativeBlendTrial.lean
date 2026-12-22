import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalReport
import CFDLean.Exec.FV.Contracts.EulerHO.NativeRadial

/-! Compare the complete cell updates using their own signed mean entropy transfers. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open EulerBoundary
open Mesh2D (Values)
open E1.Interval

structure BlendTransfers (c : PhysicalConfig) (α : Type) where
  inside : Cells α c.mesh.inside
  outside : Cells α c.mesh.outside

private def decodedTransfers {c : PhysicalConfig} (q : BlendTransfers c Float) :
    Except FaceFailure (BlendTransfers c ℚ) := do
  return ⟨← decodedCells q.inside, ← decodedCells q.outside⟩

private def advanceTrial (c : PhysicalConfig) (dt : Float) (u : Cells Float c.mesh.cells)
    (q : BlendTransfers c Float) : Cells Float c.mesh.cells :=
  let model := CartesianEuler.model c.gamma Float.abs Float.sqrt max (admissibleFloat c.gamma)
  Fixed2D.advanceFromTransfers c.mesh.native c.mesh.nativeTopology model 1 dt u q.inside q.outside

private def amount (p : Nat) (q : ℚ) : Eval p := ⟨round p q q⟩

private def localDelta {c : PhysicalConfig} (p terms : Nat) (dt : ℚ)
    (u low candidate : Cells ℚ c.mesh.cells) (lowQ candidateQ : BlendTransfers c ℚ) :
    Values (Eval p) c.mesh.cells :=
  let lowLedger := evaluateMeanStageEntropy p terms c dt u low lowQ.inside lowQ.outside
  let newLedger := evaluateMeanStageEntropy p terms c dt u candidate candidateQ.inside candidateQ.outside
  let lowResidual := Mesh2D.scatter c.mesh.exact lowLedger.interior lowLedger.boundary
  let newResidual := Mesh2D.scatter c.mesh.exact newLedger.interior newLedger.boundary
  Vector.ofFn fun i : Fin c.mesh.cells =>
    let ent (values : Cells ℚ c.mesh.cells) :=
      (evaluateSampleEntropy p terms c.gammaExact values[i] (#v[] : Values ℚ 0) #v[]).meanEntropy
    ent candidate - ent low + amount p (dt / c.mesh.exact.volume[i]) * (newResidual[i] - lowResidual[i])

private def changedCells {c : PhysicalConfig} (candidate low : BlendTransfers c Float) :
    Values Bool c.mesh.cells :=
  let interior := Fin.foldl c.mesh.inside (fun (touched : Values Bool c.mesh.cells) f =>
    if nativeWords candidate.inside[f] == nativeWords low.inside[f] then touched
    else
      let record := c.mesh.native.interior[f]
      (touched.set record.owner true).set record.neighbor true) (Vector.replicate c.mesh.cells false)
  Fin.foldl c.mesh.outside (fun touched f =>
    if nativeWords candidate.outside[f] == nativeWords low.outside[f] then touched
    else touched.set c.mesh.native.boundary[f].1 true) interior

inductive BlendMargin where
  | identity
  | enclosure (precision : Nat) (box : E1.Interval.Dyadic)

structure BlendTrial (c : PhysicalConfig) where
  newState : Cells Float c.mesh.cells
  margins : Values BlendMargin c.mesh.cells

/-- All incident transfers take part in each comparison. Matching words
establish equality only when the two candidates also share input and clock. -/
def checkBlendTrial (c : PhysicalConfig) (dt : Float) (u : Cells Float c.mesh.cells)
    (low candidate : BlendTransfers c Float) : Except FaceFailure (BlendTrial c) := do
  let exactDt ← exactWord dt
  unless 0 < exactDt do throw { reason := "invalid-blend-step" }
  let exactU ← decodedCells u
  let loState := advanceTrial c dt u low
  let newState := advanceTrial c dt u candidate
  let loExact ← decodedCells loState
  let newExact ← decodedCells newState
  unless loExact.toArray.all (fun value => admissibleQ c.gammaExact value.get) do
    throw { reason := "inadmissible-low-order-blend-update" }
  unless newExact.toArray.all (fun value => admissibleQ c.gammaExact value.get) do
    throw { reason := "inadmissible-blended-update" }
  let touched := changedCells candidate low
  let lowQ ← decodedTransfers low
  let newQ ← decodedTransfers candidate
  let reports : Array (Nat × Thunk (Array E1.Interval.Result)) :=
    #[160, 320, 640, 1024].map fun p =>
      (p, Thunk.mk fun _ => (localDelta p (epoLogTerms p) exactDt exactU loExact newExact lowQ newQ).toArray.map Eval.result)
  let margins ← Vector.ofFnM fun i : Fin c.mesh.cells => do
    if !touched[i] && nativeWords newState[i] == nativeWords loState[i] then
      return BlendMargin.identity
    for (p, values) in reports do
      if let some (.ok box) := values.get[i.val]? then
        if box.hi ≤ 0 then return BlendMargin.enclosure p box
        if 0 < box.lo then throw { reason := "blend-entropy-budget-exceeded" }
    throw { reason := "interval-inconclusive-blend-budget" }
  return ⟨newState, margins⟩

end CFDLean.Exec.FV.Contracts.EulerHO
