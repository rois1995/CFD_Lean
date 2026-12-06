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

/-- The non-negative face coefficients are added at both incidences, or once at a boundary. -/
def cellRateSums (indices : CellIndex m) (coefficient : m.Face → α) : Vector α m.cells.size :=
  Id.run (accumulate indices coefficient)

omit [Mul α] [Div α] [LT α] [DecidableLT α] in
theorem cellRateSums_eq_fold (indices : CellIndex m) (coefficient : m.Face → α) :
    cellRateSums indices coefficient =
      m.orderedFaces.foldl (fun acc face =>
        Internal.updateIncidentCells (· + ·) (· + ·) indices acc face (coefficient face))
        (Vector.replicate _ 0) := by
  simp only [cellRateSums, accumulate, Array.id_run_foldlM]
  rfl

private def normalizedRate (two : α) (sums : Vector α m.cells.size) (i : Fin m.cells.size) : α :=
  sums[i] / (two * m.measure m.cells[i])

/-- Cell rates for already validated coefficients and positive measures.
Supply the backend's representation of two without requiring its full Scalar interface. -/
def cellRates (indices : CellIndex m) (two : α) (coefficient : m.Face → α) :
    Vector α m.cells.size :=
  Vector.ofFn (normalizedRate two (cellRateSums indices coefficient))

omit [LT α] [DecidableLT α] in
theorem cellRates_get (indices : CellIndex m) (two : α) (coefficient : m.Face → α)
    (i : Fin m.cells.size) :
    (cellRates indices two coefficient)[i] =
      (cellRateSums indices coefficient)[i] / (two * m.measure m.cells[i]) := by
  simp [cellRates, normalizedRate, Fin.getElem_fin]

private def selectRate (best : α × Nat) (i : Nat) (rate : α) : α × Nat :=
  if best.1 < rate then (rate, i) else best

/-- Reduce already validated cell rates in slot order, retaining the first slot on ties. -/
def maximumCellRate {n : Nat} (rates : Vector α n) : α × Nat :=
  Fin.foldl n (fun best i => selectRate best i.val rates[i]) (0, 0)

/-- All slots have the same supplied rate, so the first slot is the maximum. -/
def constantCellRateMaximum (valid : α → Bool) (rate : α) : Except Nat (α × Nat) :=
  if valid rate then .ok (rate, 0) else .error 0

private def validatedFaceRate (indices : CellIndex m) (valid : α → Bool)
    (rate : FaceRate m.Area S α) (pair : m.Face → S × S) (face : m.Face) : Except Nat α := do
  let owner := indices.slot (m.incidentCell (m.owner face))
  let (left, right) := pair face
  match rate (m.area face) left right with
  | none => throw owner.val
  | some value =>
    if !valid value || value < 0 then throw owner.val
    pure value

/-- Validate ordered face coefficients before reading cell volumes. A face failure reports its owner.
The maximum is over normalized cell rates in slot order, with the first slot breaking ties. -/
def cellRateMaximum (indices : CellIndex m) (two : α) (valid : α → Bool)
    (rate : FaceRate m.Area S α) (pair : m.Face → S × S) : Except Nat (α × Nat) := do
  let sums ← accumulate indices (validatedFaceRate indices valid rate pair)
  (List.finRange m.cells.size).foldlM (fun best i => do
    let volume := m.measure m.cells[i]
    if !valid volume || !(0 < volume) then throw i.val
    let localRate := normalizedRate two sums i
    if !valid localRate || localRate < 0 then throw i.val
    pure (selectRate best i.val localRate)) (0, 0)

private theorem checkedFold {X Y E : Type} (items : List X) (start : Y)
    (checked : Y → X → Except E Y) (step : Y → X → Y)
    (ok : ∀ i ∈ items, ∀ b, checked b i = .ok (step b i)) :
    items.foldlM checked start = .ok (items.foldl step start) := by
  induction items generalizing start with
  | nil => rfl
  | cons i items ih =>
    rw [List.foldlM_cons, ok i (by simp)]
    exact ih _ (fun j hj => ok j (List.mem_cons_of_mem _ hj))

/-- Once the face, volume and rate checks are satisfied, the checked scan reads the pure cell rates. -/
theorem cellRateMaximum_eq_ok (indices : CellIndex m) (two : α) (valid : α → Bool)
    (rate : FaceRate m.Area S α) (pair : m.Face → S × S) (coefficient : m.Face → α)
    (facesOk : ∀ face ∈ m.orderedFaces,
      rate (m.area face) (pair face).1 (pair face).2 = some (coefficient face) ∧
        valid (coefficient face) = true ∧ ¬ coefficient face < 0)
    (volumesOk : ∀ i : Fin m.cells.size, valid (m.measure m.cells[i]) = true ∧ 0 < m.measure m.cells[i])
    (ratesOk : ∀ i : Fin m.cells.size,
      let r := (cellRates indices two coefficient)[i]
      valid r = true ∧ ¬ r < 0) :
    cellRateMaximum indices two valid rate pair =
      .ok (maximumCellRate (cellRates indices two coefficient)) := by
  have sums : accumulate indices (validatedFaceRate indices valid rate pair) =
      .ok (cellRateSums indices coefficient) := by
    unfold accumulate
    rw [← Array.foldlM_toList, cellRateSums_eq_fold, ← Array.foldl_toList]
    apply checkedFold
    intro face hf values
    obtain ⟨eqRate, isValid, nonneg⟩ := facesOk face (Array.mem_toList_iff.mp hf)
    have validated : validatedFaceRate indices valid rate pair face = .ok (coefficient face) := by
      simp [validatedFaceRate, eqRate, isValid, nonneg] <;> rfl
    rw [validated]
    rfl
  unfold cellRateMaximum maximumCellRate
  rw [sums, Fin.foldl_eq_finRange_foldl]
  change (List.finRange m.cells.size).foldlM _ (0, 0) = _
  apply checkedFold
  intro i _ best
  obtain ⟨validVolume, positive⟩ := volumesOk i
  have hr : (cellRates indices two coefficient)[i] =
      normalizedRate two (cellRateSums indices coefficient) i :=
    cellRates_get indices two coefficient i
  obtain ⟨validRate, nonneg⟩ := ratesOk i
  rw [hr] at validRate nonneg
  simp only [Fin.getElem_fin] at validVolume positive
  simp [validVolume, positive, validRate, nonneg, hr] <;> rfl

end CFDLean.Exec.FV
