import CFDLean.Exec.FV.Kernel

namespace CFDLean.Exec.FV

variable {α β S R T U : Type} {m : Mesh α} {n : Mesh β}
variable {rel : S → R → Prop}

theorem lift_related (model : Model α m.Area S) (reference : Model β n.Area R)
    (components : Components α S) (referenceComponents : Components β R)
    (reconstruct : ScalarReconstruction m) (referenceReconstruct : ScalarReconstruction n)
    (stencil : m.Cell → Array m.Cell) (referenceStencil : n.Cell → Array n.Cell)
    (cells : CellIndex m) (referenceCells : CellIndex n)
    (incidences : IncidenceIndex m) (referenceIncidences : IncidenceIndex n)
    (u : CellField m S) (v : CellField n R) (aligned : m.Incidence → n.Incidence)
    (relatedTraces : ∀ i, rel
      ((Internal.cellTraces model components reconstruct stencil u (m.incidentCell i)).get
        (incidences.slot i))
      ((Internal.cellTraces reference referenceComponents referenceReconstruct referenceStencil v
        (n.incidentCell (aligned i))).get (referenceIncidences.slot (aligned i))))
    (i : m.Incidence) :
    rel (lift model components reconstruct stencil cells incidences u i)
      (lift reference referenceComponents referenceReconstruct referenceStencil
        referenceCells referenceIncidences v (aligned i)) := by
  rw [lift_apply, lift_apply]
  exact relatedTraces i

theorem transfers_related (flux : NumericalTransfer m.Area S) (reference : NumericalTransfer n.Area R)
    (exterior : ExteriorTrace T m S) (referenceExterior : ExteriorTrace U n R)
    (time : T) (referenceTime : U) (traces : m.Incidence → S) (referenceTraces : n.Incidence → R)
    (alignIncidence : m.Incidence → n.Incidence) (alignBoundary : m.BoundaryTag → n.BoundaryTag)
    (face : m.Face) (referenceFace : n.Face)
    (owner : n.owner referenceFace = alignIncidence (m.owner face))
    (neighbor : n.neighbor referenceFace = (m.neighbor face).map alignIncidence alignBoundary)
    (trace : ∀ i, rel (traces i) (referenceTraces (alignIncidence i)))
    (boundary : ∀ tag x y, rel x y →
      rel (exterior time face tag x) (referenceExterior referenceTime referenceFace (alignBoundary tag) y))
    (transfer : ∀ a b c d, rel a b → rel c d →
      rel (flux (m.area face) a c) (reference (n.area referenceFace) b d)) :
    rel (transfers flux exterior time traces face)
      (transfers reference referenceExterior referenceTime referenceTraces referenceFace) := by
  unfold transfers facePair
  rw [owner, neighbor]
  apply transfer _ _ _ _ (trace (m.owner face))
  cases m.neighbor face with
  | inl i => exact trace i
  | inr tag => exact boundary tag _ _ (trace (m.owner face))

private theorem foldl_related {F G X Y : Type} {s : X → Y → Prop}
    (align : F → G) (faces : List F)
    (add : X → F → X) (referenceAdd : Y → G → Y)
    (step : ∀ x y f, s x y → s (add x f) (referenceAdd y (align f)))
    (x : X) (y : Y) (initial : s x y) :
    s (faces.foldl add x) ((faces.map align).foldl referenceAdd y) := by
  induction faces generalizing x y with
  | nil => exact initial
  | cons f _ ih => exact ih _ _ (step _ _ f initial)

/-- The face relation follows the stored order. The action witness includes the owner update
and then the neighbor update on the resulting slots, also for self-faces. -/
theorem scatterSlots_related (model : Model α m.Area S) (reference : Model β n.Area R)
    (cells : CellIndex m) (referenceCells : CellIndex n)
    (flux : m.Face → S) (referenceFlux : n.Face → R)
    (slots : Vector S m.cells.size → Vector R n.cells.size → Prop)
    (align : m.Face → n.Face)
    (faces : n.orderedFaces.toList = m.orderedFaces.toList.map align)
    (zero : slots (Vector.replicate _ model.zero) (Vector.replicate _ reference.zero))
    (add : ∀ x y f, slots x y →
      slots (Internal.addFace model cells x f (flux f))
        (Internal.addFace reference referenceCells y (align f) (referenceFlux (align f)))) :
    slots (scatterSlots model cells flux) (scatterSlots reference referenceCells referenceFlux) := by
  simp only [scatterSlots, ← Array.foldl_toList, faces]
  exact foldl_related align m.orderedFaces.toList (fun x f => Internal.addFace model cells x f (flux f))
      (fun y g => Internal.addFace reference referenceCells y g (referenceFlux g)) add _ _ zero

theorem volume_related [Div α] [Div β] (model : Model α m.Area S) (reference : Model β n.Area R)
    (one : α) (referenceOne : β) (residual : T → CellField m S → CellField m S)
    (referenceResidual : U → CellField n R → CellField n R)
    (time : T) (referenceTime : U) (amount : CellField m S) (referenceAmount : CellField n R)
    (cell : m.Cell) (referenceCell : n.Cell)
    (mass : ∀ x y, rel x y →
      rel (model.scale (one / m.measure cell) x) (reference.scale (referenceOne / n.measure referenceCell) y))
    (input : rel (amount cell) (referenceAmount referenceCell)) :
    rel ((fvOperator model one residual).solveMass time amount cell)
      ((fvOperator reference referenceOne referenceResidual).solveMass referenceTime referenceAmount referenceCell) :=
  mass _ _ input

theorem advanceFE_related (op : SemiDiscrete T S) (reference : SemiDiscrete U R)
    (scale : T → S → S) (referenceScale : U → R → R) (sub : S → S → S) (referenceSub : R → R → R)
    (time dt : T) (referenceTime referenceDt : U) (u : S) (v : R)
    (residual : rel (op.residual time u) (reference.residual referenceTime v))
    (mass : ∀ x y, rel x y → rel (op.solveMass time x) (reference.solveMass referenceTime y))
    (scaled : ∀ x y, rel x y → rel (scale dt x) (referenceScale referenceDt y))
    (subtract : ∀ x y, rel x y → rel (sub u x) (referenceSub v y)) :
    rel (advanceFE op scale sub time dt u) (advanceFE reference referenceScale referenceSub
      referenceTime referenceDt v) :=
  subtract _ _ (scaled _ _ (mass _ _ residual))

/-- The uniform scalar profile preserves the legacy negation, division and
multiplication order. The division witness carries the mass-domain premise. -/
theorem advanceUniformScalar_related [Scalar α] [Scalar β] {scalar : α → β → Prop}
    (model : Model α m.Area α) (reference : Model β n.Area β)
    (op : SemiDiscrete α (CellField m α)) (referenceOp : SemiDiscrete β (CellField n β))
    (time dt : α) (referenceTime referenceDt : β) (u : CellField m α) (v : CellField n β)
    (cell : m.Cell) (referenceCell : n.Cell)
    (state : scalar (u cell) (v referenceCell))
    (residual : scalar (op.residual time u cell) (referenceOp.residual referenceTime v referenceCell))
    (step : scalar dt referenceDt)
    (negate : ∀ {a b}, scalar a b → scalar (-a) (-b))
    (divide : ∀ {a b}, scalar a b → scalar (a / m.measure cell) (b / n.measure referenceCell))
    (multiply : ∀ {a b c d}, scalar a b → scalar c d → scalar (a * c) (b * d))
    (add : ∀ {a b c d}, scalar a b → scalar c d → scalar (a + c) (b + d)) :
    scalar (Internal.advanceProfile .uniformBurgers model (scalarComponents α) op time dt u cell)
      (Internal.advanceProfile .uniformBurgers reference (scalarComponents β) referenceOp
        referenceTime referenceDt v referenceCell) :=
  add state (multiply step (divide (negate residual)))

end CFDLean.Exec.FV
