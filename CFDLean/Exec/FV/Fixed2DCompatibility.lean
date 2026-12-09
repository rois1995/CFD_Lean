import CFDLean.Exec.FV.Indexed2D
import CFDLean.Exec.Euler2D

namespace CFDLean.Exec.FV

variable {α S : Type} {m : Mesh α}

theorem lift_firstOrder (model : Model α m.Area S) (coordinates : Components α S)
    (stencilCells : m.Cell → Array m.Cell) (indices : CellIndex m) (incidenceIndex : IncidenceIndex m)
    (u : CellField m S) (i : m.Incidence)
    (noMap : model.variableMap = none)
    (roundTrip : ∀ cell, coordinates.pack (coordinates.unpack cell) = cell) :
    lift model coordinates firstOrder stencilCells indices incidenceIndex u i = u (m.incidentCell i) := by
  rw [lift_apply]
  unfold Internal.cellTraces Internal.cellTracesWithComponents
  rw [noMap]
  dsimp only [firstOrder]
  simp only [roundTrip]
  split <;> simp [Vector.get]

end CFDLean.Exec.FV

namespace CFDLean.Exec.FV.Fixed2D

open Mesh2D (Area Values)

variable {α S : Type} {n ni nb : Nat}

abbrev Trace (records : Mesh2D.Mesh α n ni nb) (topology : Indexed2D.Topology α n ni nb) (S : Type) :=
  (Indexed2D.mesh records topology).Incidence → S

/-- Cache one oriented transfer per face. The fixed driver also reads these for diagnostics. -/
def faceArrays (records : Mesh2D.Mesh α n ni nb) (topology : Indexed2D.Topology α n ni nb)
    (flux : NumericalTransfer (Area α) S) (traces : Trace records topology S) (ext : Values S nb) :
    Values S ni × Values S nb :=
  let transfer := transfers (m := Indexed2D.mesh records topology) flux
    (fun (_ : Unit) _ tag _ => ext[tag]) () traces
  (Vector.ofFn fun f => transfer (.inl f), Vector.ofFn fun f => transfer (.inr f))

def firstTraces (records : Mesh2D.Mesh α n ni nb) (topology : Indexed2D.Topology α n ni nb)
    (model : Model α (Area α) S) (components : Components α S) (u : Values S n) :
    Trace records topology S :=
  let m := Indexed2D.mesh records topology
  let stored := liftCells (m := m) model components firstOrder (fun cell => #[cell]) u.get
  let cells := Indexed2D.cellIndex records topology
  let incidences := Indexed2D.incidenceIndex records topology
  fun i => stored.get cells incidences i

theorem transfers_eqGeneric (records : Mesh2D.Mesh α n ni nb)
    (topology : Indexed2D.Topology α n ni nb) (flux : NumericalTransfer (Area α) S)
    (model : Model α (Area α) S) (components : Components α S)
    (u : Values S n) (ext : Values S nb) (noMap : model.variableMap = none)
    (roundTrip : ∀ cell, components.pack (components.unpack cell) = cell) :
    faceArrays records topology flux (firstTraces records topology model components u) ext =
      Mesh2D.transfers records flux u ext := by
  have traces (i : Indexed2D.Incidence ni nb) :
      firstTraces records topology model components u i = u[Indexed2D.incidentCell records i] :=
    lift_firstOrder (m := Indexed2D.mesh records topology) model components (fun cell => #[cell])
      (Indexed2D.cellIndex records topology) (Indexed2D.incidenceIndex records topology) u.get i noMap roundTrip
  apply Prod.ext
  · apply Vector.ext
    intro f hi
    let j : Fin ni := ⟨f, hi⟩
    simp only [faceArrays, Mesh2D.transfers, Vector.getElem_ofFn]
    change flux records.interior[j].area
      (firstTraces records topology model components u (.inl (j, false)))
      (firstTraces records topology model components u (.inl (j, true))) = _
    rw [traces, traces]
    rfl
  · apply Vector.ext
    intro f hi
    let j : Fin nb := ⟨f, hi⟩
    simp only [faceArrays, Mesh2D.transfers, Vector.getElem_ofFn]
    change flux records.boundary[j].2 (firstTraces records topology model components u (.inr j)) ext[j] = _
    rw [traces]
    rfl

def advanceFromTransfers [Div α] (records : Mesh2D.Mesh α n ni nb)
    (topology : Indexed2D.Topology α n ni nb) (model : Model α (Area α) S)
    (one dt : α) (u : Values S n) (inside : Values S ni) (outside : Values S nb) : Values S n :=
  let m := Indexed2D.mesh records topology
  let cells := Indexed2D.cellIndex records topology
  let stored := scatterSlots (m := m) model cells (Indexed2D.faceValues inside.get outside.get)
  let op := fvOperator (m := m) model one (fun _ _ cell => stored[cells.slot cell])
  Vector.ofFn (advanceFV (m := m) model op dt dt u.get)

theorem advance_eqGeneric [Div α] [Zero S] [Add S] [Sub S]
    (records : Mesh2D.Mesh α n ni nb) (topology : Indexed2D.Topology α n ni nb)
    (model : Model α (Area α) S)
    (hZero : model.zero = 0) (hAdd : model.add = (· + ·)) (hSub : model.sub = (· - ·))
    (one dt : α) (u : Values S n) (inside : Values S ni) (outside : Values S nb) :
    advanceFromTransfers records topology model one dt u inside outside =
      Mesh2D.advance records model.scale dt u (Mesh2D.scatter records inside outside) := by
  let m := Indexed2D.mesh records topology
  let index := Indexed2D.cellIndex records topology
  let flux := Indexed2D.faceValues inside.get outside.get
  have residual (i : Fin n) :
      scatter (m := m) model index flux i = (Mesh2D.scatter records inside outside)[i] := by
    change (scatterSlots (m := m) model index flux).toArray[i.val]'(by simp [m]) = _
    apply getElem_congr_coll
    simp only [scatterSlots, Internal.addFace, hZero, hAdd, hSub]
    exact Indexed2D.incidenceFold_eq records topology (· + ·) (· - ·) 0
      (fun f => inside[f]) (fun f => outside[f])
  apply Vector.ext
  intro i hi
  simp only [advanceFromTransfers, Mesh2D.advance, Vector.getElem_ofFn, advanceFV, fvOperator, hSub]
  change u[i] - model.scale (dt / records.volume[i]) (scatter (m := m) model index flux ⟨i, hi⟩) = _
  rw [residual]
  rfl

def firstOrderStep [Div α] (records : Mesh2D.Mesh α n ni nb)
    (topology : Indexed2D.Topology α n ni nb) (model : Model α (Area α) S)
    (components : Components α S) (flux : NumericalTransfer (Area α) S)
    (one dt : α) (u : Values S n) (ext : Values S nb) :
    Values S n × Values S ni × Values S nb :=
  let m := Indexed2D.mesh records topology
  let stored := liftCells (m := m) model components firstOrder (fun cell => #[cell]) u.get
  let (inside, outside) := stored.use (Indexed2D.cellIndex records topology)
    (Indexed2D.incidenceIndex records topology) (fun traces => faceArrays records topology flux traces ext)
  (advanceFromTransfers records topology model one dt u inside outside, inside, outside)

def firstOrderStepStored [Div α] (records : Mesh2D.Mesh α n ni nb)
    (topology : Indexed2D.Topology α n ni nb) (model : Model α (Area α) S)
    (components : Components α S) (flux : NumericalTransfer (Area α) S)
    (one dt : α) (u : Values S n) (ext : Values S nb) :
    Values S n × Values S ni × Values S nb :=
  let (next, inside, outside) := firstOrderStep records topology model components flux one dt u ext
  (next.map components.materialize, inside, outside)

theorem firstOrderStepStored_eq [Div α] (records : Mesh2D.Mesh α n ni nb)
    (topology : Indexed2D.Topology α n ni nb) (model : Model α (Area α) S)
    (components : Components α S) (flux : NumericalTransfer (Area α) S)
    (one dt : α) (u : Values S n) (ext : Values S nb)
    (roundTrip : ∀ state, components.pack (components.unpack state) = state) :
    firstOrderStepStored records topology model components flux one dt u ext =
      firstOrderStep records topology model components flux one dt u ext := by
  have store : components.materialize = id := funext (components.materialize_eq roundTrip)
  cases h : firstOrderStep records topology model components flux one dt u ext with
  | mk next faces =>
    rcases faces with ⟨inside, outside⟩
    simp [firstOrderStepStored, h, store]

theorem step_eqGeneric [Div α] [Zero S] [Add S] [Sub S]
    (records : Mesh2D.Mesh α n ni nb) (topology : Indexed2D.Topology α n ni nb)
    (model : Model α (Area α) S)
    (hZero : model.zero = 0) (hAdd : model.add = (· + ·)) (hSub : model.sub = (· - ·))
    (components : Components α S) (flux : NumericalTransfer (Area α) S)
    (one dt : α) (u : Values S n) (ext : Values S nb) (noMap : model.variableMap = none)
    (roundTrip : ∀ cell, components.pack (components.unpack cell) = cell) :
    firstOrderStep records topology model components flux one dt u ext =
      (Mesh2D.step records model.scale flux dt u ext, Mesh2D.transfers records flux u ext) := by
  change (let (inside, outside) :=
      faceArrays records topology flux (firstTraces records topology model components u) ext
    (advanceFromTransfers records topology model one dt u inside outside, inside, outside)) = _
  unfold Mesh2D.step
  rw [transfers_eqGeneric records topology flux model components u ext noMap roundTrip]
  cases h : Mesh2D.transfers records flux u ext with
  | mk inside outside =>
    change (advanceFromTransfers records topology model one dt u inside outside, inside, outside) = _
    rw [advance_eqGeneric records topology model hZero hAdd hSub]

open Mesh2D.Euler (State physical)

def eulerModel [Zero α] [Add α] [Sub α] [Mul α] [Div α] [OfNat α 1] [OfNat α 2]
    (γ : α) (abs sqrt : α → α) (max : α → α → α)
    (admissible : State α → Prop) (test : State α → Bool) : Model α (Area α) (State α) where
  zero := fun _ => 0
  add := fun l r k => l k + r k
  sub := fun l r k => l k - r k
  scale := fun a u k => a * u k
  flux := physical γ
  speed := Mesh2D.Euler.waveSpeed γ abs sqrt max
  admissible := admissible
  testAdmissible := test

theorem flux_eqGeneric [Zero α] [Add α] [Sub α] [Mul α] [Div α] [OfNat α 1] [OfNat α 2]
    (γ : α) (abs sqrt : α → α) (max : α → α → α)
    (admissible : State α → Prop) (test : State α → Bool) :
    rusanov (eulerModel γ abs sqrt max admissible test) (1 / 2) =
      Mesh2D.Euler.flux γ abs sqrt max := rfl

def eulerTransfer [Scalar α] [OfNat α 1] [OfNat α 2]
    (γ : α) (abs sqrt : α → α) (max : α → α → α)
    (admissible : State α → Prop) (test : State α → Bool) : NumericalTransfer (Area α) (State α) :=
  Internal.rusanovProfile .fixedEuler2D (eulerModel γ abs sqrt max admissible test)
    (conservedComponents α 4) (1 / 2)

theorem eulerTransfer_eq_legacy [Scalar α] [OfNat α 1] [OfNat α 2]
    (γ : α) (abs sqrt : α → α) (max : α → α → α)
    (admissible : State α → Prop) (test : State α → Bool) :
    eulerTransfer γ abs sqrt max admissible test = Mesh2D.Euler.flux γ abs sqrt max := rfl

end CFDLean.Exec.FV.Fixed2D
