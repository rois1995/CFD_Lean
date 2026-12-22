import CFDLean.Exec.FV.Contracts.EulerHO.NativeBlendTrial
import CFDLean.Exec.FV.Contracts.EulerHO.NativeWeakBudget

/-! Inspect the complete incident row of each cell affected by a face-factor proposal. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open EulerBoundary
open E1.Interval
open Mesh2D (Values)

abbrev BlendFace (c : PhysicalConfig) := Indexed2D.Face c.mesh.inside c.mesh.outside

abbrev BlendIncidence (c : PhysicalConfig) := BlendFace c × Bool
abbrev BlendIncidenceRows (c : PhysicalConfig) := Values (Array (BlendIncidence c)) c.mesh.cells

private def appendIncidence {c : PhysicalConfig} (rows : BlendIncidenceRows c) (cell : Fin c.mesh.cells)
    (event : BlendIncidence c) : BlendIncidenceRows c :=
  rows.set cell (rows[cell].push event)

private def incidenceRows (c : PhysicalConfig) : BlendIncidenceRows c :=
  let mesh := c.mesh.native
  let inside := Fin.foldl c.mesh.inside (fun (rows : BlendIncidenceRows c) f =>
    let record := mesh.interior[f]
    appendIncidence (appendIncidence rows record.owner (.inl f, false)) record.neighbor (.inl f, true))
    (Vector.replicate c.mesh.cells #[])
  Fin.foldl c.mesh.outside (fun rows f =>
    appendIncidence rows mesh.boundary[f].1 (.inr f, false)) inside

def sumBlendRow {c : PhysicalConfig} {S : Type} (add sub : S → S → S)
    (zero : S) (transfer : BlendFace c → S) (row : Array (BlendIncidence c)) : S :=
  row.foldl (fun saved (face, incoming) => if incoming then sub saved (transfer face)
    else add saved (transfer face)) zero

private theorem appendIncidence_related {c : PhysicalConfig} {S : Type} (add sub : S → S → S)
    (zero : S) (transfer : BlendFace c → S) (rows : BlendIncidenceRows c) (values : Values S c.mesh.cells)
    (cell : Fin c.mesh.cells) (event : BlendIncidence c)
    (related : ∀ i : Fin c.mesh.cells, sumBlendRow add sub zero transfer rows[i] = values[i]) :
    ∀ i : Fin c.mesh.cells, sumBlendRow add sub zero transfer (appendIncidence rows cell event)[i] =
      (values.set cell (if event.2 then sub values[cell] (transfer event.1)
                           else add values[cell] (transfer event.1)))[i] := by
  intro i
  by_cases same : i.val = cell.val
  · have eq : i = cell := Fin.ext same
    subst i
    simpa [appendIncidence, Vector.getElem_set, sumBlendRow, Array.foldl_push] using
      congrArg (fun v => if event.2 then sub v (transfer event.1) else add v (transfer event.1)) (related cell)
  · simpa [appendIncidence, Vector.getElem_set, same, Ne.symm same] using related i

private theorem incidenceRows_refines {c : PhysicalConfig} {S : Type} (add sub : S → S → S)
    (zero : S) (transfer : BlendFace c → S) (cell : Fin c.mesh.cells) :
    let mesh := c.mesh.native
    let indexed := Indexed2D.mesh mesh c.mesh.nativeTopology
    let idx := Indexed2D.cellIndex mesh c.mesh.nativeTopology
    let ordered := indexed.orderedFaces.foldl
      (fun values face => Internal.updateIncidentCells add sub idx values face (transfer face))
      (Vector.replicate indexed.cells.size zero)
    sumBlendRow add sub zero transfer (incidenceRows c)[cell] = ordered[idx.slot cell] := by
  let mesh := c.mesh.native
  let inside (v : Values S c.mesh.cells) (f : Fin c.mesh.inside) :=
    let record := mesh.interior[f]
    (v.set record.owner (add v[record.owner] (transfer (.inl f)))).set
      record.neighbor (sub v[record.neighbor] (transfer (.inl f)))
  let outside (v : Values S c.mesh.cells) (f : Fin c.mesh.outside) :=
    let owner := mesh.boundary[f].1
    v.set owner (add v[owner] (transfer (.inr f)))
  let initial : Values S c.mesh.cells := Vector.replicate c.mesh.cells zero
  let relation (rows : BlendIncidenceRows c) (values : Values S c.mesh.cells) :=
    ∀ i : Fin c.mesh.cells, sumBlendRow add sub zero transfer rows[i] = values[i]
  have followed : relation (incidenceRows c)
      (Fin.foldl c.mesh.outside outside (Fin.foldl c.mesh.inside inside initial)) := by
    unfold incidenceRows
    refine Multidimensional.finFoldl_related (rel := relation) _ _ _ _ ?_ ?_
    · refine Multidimensional.finFoldl_related (rel := relation) _ _ _ _ ?_ ?_
      · intro i
        simp [sumBlendRow, initial]
      · intro f rows values prior
        let record := mesh.interior[f]
        let ownerRows := appendIncidence rows record.owner (.inl f, false)
        let ownerValues := values.set record.owner (add values[record.owner] (transfer (.inl f)))
        have owner : relation ownerRows ownerValues :=
          appendIncidence_related add sub zero transfer rows values record.owner (.inl f, false) prior
        have distinct : record.owner.val ≠ record.neighbor.val := fun h => record.distinct (Fin.ext h)
        have read : ownerValues[record.neighbor] = values[record.neighbor] := by
          simp [ownerValues, distinct]
        have neighbor : relation (appendIncidence ownerRows record.neighbor (.inl f, true))
            (ownerValues.set record.neighbor (sub ownerValues[record.neighbor] (transfer (.inl f)))) :=
          appendIncidence_related add sub zero transfer ownerRows ownerValues record.neighbor (.inl f, true) owner
        rw [read] at neighbor
        exact neighbor
    · intro f rows values prior
      exact appendIncidence_related add sub zero transfer rows values mesh.boundary[f].1 (.inr f, false) prior
  dsimp only
  rw [followed cell]
  have same := Indexed2D.incidenceFold_eq mesh c.mesh.nativeTopology add sub zero
    (fun f => transfer (.inl f)) (fun f => transfer (.inr f))
  have transfer_eq : Indexed2D.faceValues (fun f => transfer (.inl f)) (fun f => transfer (.inr f)) = transfer := by
    funext face
    cases face <;> rfl
  rw [transfer_eq] at same
  have observed := congrArg (fun a : Array S => a[cell.val]?) same
  have bound : cell.val < mesh.volume.size := cell.isLt
  simpa [inside, outside, initial, Indexed2D.cellIndex, bound, mesh, Fin.getElem_fin] using observed.symm

structure LocalBlendBase (c : PhysicalConfig) where
  rows : BlendIncidenceRows c
  input : Cells Float c.mesh.cells
  decoded : Cells ℚ c.mesh.cells
  low : BlendTransfers c Float
  lowState : Cells Float c.mesh.cells
  exactLow : Cells ℚ c.mesh.cells
  dt : Float
  step : ℚ

private def transferAt {c : PhysicalConfig} {α : Type} (data : BlendTransfers c α) :
    BlendFace c → CartesianEuler.State α
  | .inl f => data.inside[f]
  | .inr f => data.outside[f]

def prepareLocalBase (c : PhysicalConfig) (u : Cells Float c.mesh.cells)
    (low : BlendTransfers c Float) (dt : Float) : Except FaceFailure (LocalBlendBase c) := do
  let step ← exactWord dt
  let model := CartesianEuler.model c.gamma Float.abs Float.sqrt max (admissibleFloat c.gamma)
  let lowState := Fixed2D.advanceFromTransfers c.mesh.native c.mesh.nativeTopology model 1 dt u low.inside low.outside
  return ⟨incidenceRows c, u, ← decodedCells u, low, lowState, ← decodedCells lowState, dt, step⟩

def localBlendState {c : PhysicalConfig} (data : LocalBlendBase c)
    (transfer : BlendFace c → NativeState) (cell : Fin c.mesh.cells) : NativeState :=
  let mesh := Indexed2D.mesh c.mesh.native c.mesh.nativeTopology
  let model := CartesianEuler.model c.gamma Float.abs Float.sqrt max (admissibleFloat c.gamma)
  let flow := sumBlendRow model.add model.sub model.zero transfer data.rows[cell]
  let operation := fvOperator (m := mesh) model 1 (fun _ _ _ => flow)
  advanceFV model operation data.dt data.dt data.input.get cell

theorem localState_refines {c : PhysicalConfig} (data : LocalBlendBase c)
    (rows : data.rows = incidenceRows c) (inside : Cells Float c.mesh.inside)
    (outside : Cells Float c.mesh.outside) (cell : Fin c.mesh.cells) :
    localBlendState data (Indexed2D.faceValues inside.get outside.get) cell =
      (Fixed2D.advanceFromTransfers c.mesh.native c.mesh.nativeTopology
        (CartesianEuler.model c.gamma Float.abs Float.sqrt max (admissibleFloat c.gamma))
        1 data.dt data.input inside outside)[cell] := by
  unfold localBlendState Fixed2D.advanceFromTransfers advanceFV fvOperator
  rw [rows]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  congr 2
  exact incidenceRows_refines _ _ _ _ _

private def signedTransferChange {c : PhysicalConfig} (data : LocalBlendBase c)
    (p : Nat) (incident : BlendIncidence c) (delta : CartesianEuler.State ℚ) : Eval p :=
  let pair i := evaluateEntropyPair p (epoLogTerms p) c.gammaExact data.decoded[i] delta
  let raw := match incident.1 with
    | .inl f =>
      let record := c.mesh.exact.interior[f]
      (⟨round p (1/2) (1/2)⟩ : Eval p) * (pair record.owner + pair record.neighbor)
    | .inr f => pair c.mesh.exact.boundary[f].1
  if incident.2 then -raw else raw

private def localBudgetCheck {c : PhysicalConfig} (data : LocalBlendBase c)
    (transfer : BlendFace c → NativeState) (cell : Fin c.mesh.cells) : Except FaceFailure Unit := do
  let next := localBlendState data transfer cell
  let low := data.lowState[cell]
  let original := data.rows[cell]
  unless admissibleFloat c.gamma next do throw { reason := "inadmissible-blended-update" }
  if nativeWords next == nativeWords low &&
      original.all (fun (f, _) => nativeWords (transfer f) == nativeWords (transferAt data.low f)) then return ()
  let exact ← CartesianEuler.pack <$> exactState next
  unless admissibleQ c.gammaExact exact.get do throw { reason := "inadmissible-blended-update" }
  let differences ← original.mapM fun (f, incoming) => do
    let high ← CartesianEuler.pack <$> exactState (transfer f)
    let base ← CartesianEuler.pack <$> exactState (transferAt data.low f)
    return ((f, incoming), high - base)
  let _ ← (checkNonpositive ⟨fun p =>
    let outgoing := differences.foldl (fun total (incident, delta) =>
      total + signedTransferChange data p incident delta) 0
    let factor := data.step / c.mesh.exact.volume[cell]
    stateEntropy p (epoLogTerms p) c.gammaExact exact -
      stateEntropy p (epoLogTerms p) c.gammaExact data.exactLow[cell] +
      (⟨round p factor factor⟩ : Eval p) * outgoing⟩).mapError fun problem =>
    { reason := if problem.reason == "entropy-budget-exceeded" then "blend-entropy-budget-exceeded"
      else "interval-inconclusive-blend-budget" }
  return ()

def checkChangedCells {c : PhysicalConfig} (data : LocalBlendBase c)
    (transfer : BlendFace c → NativeState) : BlendFace c → Except FaceFailure Unit
  | .inl f => do
    let face := c.mesh.native.interior[f]
    localBudgetCheck data transfer face.owner
    localBudgetCheck data transfer face.neighbor
  | .inr f => localBudgetCheck data transfer c.mesh.native.boundary[f].1

end CFDLean.Exec.FV.Contracts.EulerHO
