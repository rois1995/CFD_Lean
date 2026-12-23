import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalSpeed
import CFDLean.Exec.FV.Contracts.EulerHO.NativeSubcellRate
import CFDLean.Exec.FV.Contracts.EulerHO.NativeWeakBudget
import CFDLean.Exec.FV.Contracts.Blocks.HO.Chains

/-! Identify the actual scatter endpoints and join each pair by the existing subcell chain. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open EulerBoundary Blocks
open Mesh2D (Area Values)

private def checkPair (gamma : ℚ) (a : Area Float) (rate : Float) (left right : NativeState)
    (site : RefusalSite) (policy : String) : Except FaceFailure Nat := do
  let data : EulerFace.FaceData := ⟨gamma, ← exactArea a, ← exactWord rate, ← exactState left, ← exactState right⟩
  let coefficientSource := match site with
    | .interior _ _ => "interior-rate"
    | .boundary _ _ => "boundary-coefficient"
    | .chain _ _ _ _ _ => "chain-rate"
  let failure (reason : String) (refused : EulerFace.FaceRefusal)
      (precisions : List Nat) : FaceFailure :=
    let pair := pairRefusalJson .epoDirect policy a left right data 1 false
      ⟨rate, refused, precisions⟩ coefficientSource
    { reason, evidence := { site := some site, pair := some pair } }
  let mut precisions := []
  let mut recent := none
  for p in [160, 320, 640, 1024] do
    precisions := precisions ++ [p]
    match EulerFace.verifyReferenceFace p (epoLogTerms p) data with
    | .ok _ => return p
    | .error problem =>
      recent := some problem
      match problem with
      | .ambiguousAdmissibility | .ambiguousDefect _ | .interval _ => continue
      | .inadmissibleBar => throw (failure "inadmissible-epo-subcell-bar" problem precisions)
      | .positiveDefect _ => throw (failure "positive-epo-subcell-entropy-defect" problem precisions)
      | .nonpositiveRate => throw (failure "invalid-epo-occurrence-rate" problem precisions)
      | .inadmissibleEndpoint => throw (failure "inadmissible-epo-node" problem precisions)
  let reason := "interval-inconclusive-epo-subcell-pair"
  throw (recent.elim { reason } fun problem => failure reason problem precisions)

private structure ChainEnd where
  area : Area Float
  weight : Float
  rate : Float
  direct : Bool
  precision : Nat
  areaReversed : Bool

private abbrev EndIndex := Std.HashMap (Nat × Nat × Nat × Bool) ChainEnd

private def endKey {n : Nat} (side : Side n) (j : Nat) : Nat × Nat × Nat × Bool :=
  (side.cell.val, (match side.axis with | .alongColumns => 0 | .alongRows => 1), j, side.upper)

private def insertEnd {n q : Nat} (index : EndIndex) (side : Side n) (j : Fin q)
    (value : ChainEnd) : Except FaceFailure (EndIndex) := do
  let key := endKey side j.val
  unless !index.contains key do throw { reason := "duplicate-epo-chain-end" }
  return index.insert key value

private def indexEnds {q : Nat} {E : Type} (c : PhysicalConfig)
    (sites : PhysicalSites c.mesh q)
    (inside : Values (IntegratedFace c.mesh.cells q (InteriorNode E)) c.mesh.inside)
    (outside : Values (IntegratedFace c.mesh.cells q (BoundaryNode E)) c.mesh.outside)
    (policy : String) : Except FaceFailure EndIndex := do
  let mut result := {}
  for f in List.finRange c.mesh.inside do
    let face := inside[f]
    let other := sites.interior[f].2
    let area := face.geometry.area
    for j in List.finRange q do
      let node := face.nodes[j]
      let precision ← checkPair c.gammaExact area node.realized.rate node.left node.right
        (.interior f.val j.val) policy
      let endpoint := ⟨area, face.geometry.weights[j], node.realized.rate, false, precision, false⟩
      result ← insertEnd result face.geometry.owner j endpoint
      result ← insertEnd result other j { endpoint with area := (-area.1, -area.2), areaReversed := true }
  for f in List.finRange c.mesh.outside do
    let face := outside[f]
    let area := face.geometry.area
    for j in List.finRange q do
      let node := face.nodes[j]
      let rate := node.realized.coefficient
      let (direct, precision) ← match boundaryTransfer c.gamma area node.owner rate node.realized.resolved with
        | .exterior exterior =>
          ((checkPair c.gammaExact area rate node.owner exterior (.boundary f.val j.val) policy).map
            (false, ·)).mapError (·.atBranch node.realized.resolved.name)
        | .prescribed _ => pure (true, 0)
      result ← insertEnd result face.geometry.owner j ⟨area, face.geometry.weights[j], rate, direct, precision, false⟩
  return result

private def cellOccurrences {n q : Nat} (p : ChainNodes) (weights : Array ℚ)
    (cell : Fin n) (columns rows : Array (Values (HighOrderNative.Samples NativeState) q))
    (index : EndIndex) (select : FaceSelector (Option PhysicalSpeedSelection)) (gamma : ℚ)
    (policy : String) :
    Except FaceFailure (Array (RateOccurrence weights.size) × Bool × Nat) := do
  let mut rates := #[]
  let mut direct := false
  let mut precision := 0
  let mut offset := 0
  for (axis, traces) in #[(ChartAxis.alongColumns, columns), (.alongRows, rows)] do
    unless traces.isEmpty do
      let some group := traces[cell.val]? | throw { reason := "missing-epo-chain-samples" }
      for j in List.finRange q do
        let some lower := index[(endKey (⟨cell, axis, false, none⟩ : Side n) j.val)]?
          | throw { reason := "missing-epo-chain-lower" }
        let some upper := index[(endKey (⟨cell, axis, true, none⟩ : Side n) j.val)]?
          | throw { reason := "missing-epo-chain-upper" }
        let lowerArea ← exactArea lower.area
        let upperArea ← exactArea upper.area
        let w ← exactWord upper.weight
        let v ← exactWord lower.weight
        unless lowerArea == (-upperArea.1, -upperArea.2) && v == w do
          throw { reason := "invalid-epo-chain-geometry" }
        let point := recordedSampleValues #[group[j]]
        unless point.size == p.count do throw { reason := "invalid-epo-chain-node-count" }
        let occurrence (node : Fin p.count) (rate : Float) : Except FaceFailure (RateOccurrence weights.size) := do
          let i := offset + node.val
          if bound : i < weights.size then return ⟨⟨i, bound⟩, w, (← exactWord rate) / 2⟩
          else throw { reason := "invalid-epo-chain-sample-index" }
        direct := direct || lower.direct || upper.direct
        precision := max precision (max lower.precision upper.precision)
        unless lower.direct do
          rates := rates.push (← occurrence (p.boundary true) lower.rate)
        unless upper.direct do
          rates := rates.push (← occurrence (p.boundary false) upper.rate)
        for e in List.finRange p.edges do
          let l := p.auxiliaryNode e false
          let r := p.auxiliaryNode e true
          let some before := point[l.val]? | throw { reason := "missing-epo-auxiliary-left" }
          let some after := point[r.val]? | throw { reason := "missing-epo-auxiliary-right" }
          let axisName := match axis with
            | .alongColumns => "columns"
            | .alongRows => "rows"
          let site := RefusalSite.chain cell.val axisName j.val e.val upper.areaReversed
          let (speed, _) ← (select upper.area before after).mapError (·.atSite site)
          precision := max precision (← checkPair gamma upper.area speed before after site policy)
          rates := rates.push (← occurrence l speed) |>.push (← occurrence r speed)
        offset := offset + p.count
  unless offset == weights.size do throw { reason := "invalid-epo-subcell-count" }
  return (rates, direct, precision)

structure CheckedEpoCell (sampleCount : Nat) where
  occurrences : Array (RateOccurrence sampleCount)
  margins : Array ℚ
  directBoundary : Bool
  pairPrecision : Nat

def checkEpoOccurrences {q : Nat} {E : Type} (c : PhysicalConfig) (sites : PhysicalSites c.mesh q)
    (select : FaceSelector (Option PhysicalSpeedSelection)) (lobatto : Bool) (weights : Array ℚ)
    (samples : PhysicalSamples NativeState q)
    (inside : Values (IntegratedFace c.mesh.cells q (InteriorNode E)) c.mesh.inside)
    (outside : Values (IntegratedFace c.mesh.cells q (BoundaryNode E)) c.mesh.outside)
    (dt : ℚ) (policy : String) : Except (Option Nat × FaceFailure) (Array (CheckedEpoCell weights.size)) := do
  let index ← (indexEnds c sites inside outside policy).mapError (none, ·)
  let p := if lobatto then ChainNodes.lobatto else ChainNodes.endpoints
  (List.finRange c.mesh.cells).toArray.mapM fun i => do
    let fail := (some i.val, ·)
    let (occurrences, direct, precision) ←
      (cellOccurrences p weights i samples.columns samples.rows index select c.gammaExact policy).mapError fail
    let checked ← (checkSubcellRates weights.toVector occurrences dt c.mesh.exact.volume[i]).mapError fail
    return ⟨occurrences, Array.ofFn fun node => (checked node).margin, direct, precision⟩

end CFDLean.Exec.FV.Contracts.EulerHO
