import CFDLean.Exec.FV.Kernel

/-! Integrated face rates and cellwise CFL reduction for multidimensional FV. -/

namespace CFDLean.Exec.FV

variable {α S : Type} {m : Mesh α}
variable [Zero α] [Add α] [Mul α] [Div α] [LT α] [DecidableLT α]

/-- An integrated face rate may reject the reconstructed pair before reduction. -/
abbrev FaceRate (Area S α : Type) := Area → S → S → Option α

/-- Validate both diagonal speeds before taking their maximum. -/
def diagonalFaceRate [Max α] (model : Model α m.Area S) (valid : α → Bool) :
    FaceRate m.Area S α :=
  fun area left right =>
    let l := model.speed area left left
    let r := model.speed area right right
    if !valid l || !valid r || l < 0 || r < 0 then none else some (max l r)

private def accumulate {M : Type → Type} [Monad M] (indices : CellIndex m)
    (rate : m.Face → M α) : M (Vector α m.cells.size) :=
  m.orderedFaces.foldlM (fun acc face => do
    let value ← rate face
    pure (Internal.updateIncidentCells (· + ·) (· + ·) indices acc face value))
    (Vector.replicate _ 0)

/-- Cell rates for already validated coefficients and positive measures. -/
def cellRates (indices : CellIndex m) (two : α) (coefficient : m.Face → α) :
    Vector α m.cells.size :=
  let sums : Vector α m.cells.size := Id.run (accumulate indices coefficient)
  Vector.ofFn fun i => sums[i] / (two * m.measure m.cells[i])

/-- Validate ordered face coefficients before reading cell volumes. A face failure reports its owner.
The maximum is over normalized cell rates in slot order, with the first slot breaking ties. -/
def cellRateMaximum (indices : CellIndex m) (two : α) (valid : α → Bool)
    (rate : FaceRate m.Area S α) (pair : m.Face → S × S) : Except Nat (α × Nat) := do
  let sums ← accumulate indices fun face => do
    let owner := indices.slot (m.incidentCell (m.owner face))
    let (left, right) := pair face
    match rate (m.area face) left right with
    | none => throw owner.val
    | some value =>
      if !valid value || value < 0 then throw owner.val
      pure value
  let mut best := (0, 0)
  for i in List.finRange m.cells.size do
    let volume := m.measure m.cells[i]
    if !valid volume || !(0 < volume) then throw i.val
    let localRate := sums[i] / (two * volume)
    if !valid localRate || localRate < 0 then throw i.val
    if best.1 < localRate then best := (localRate, i.val)
  return best

end CFDLean.Exec.FV
