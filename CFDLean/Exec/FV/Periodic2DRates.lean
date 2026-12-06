import CFDLean.Exec.FV.CellRates
import CFDLean.Exec.FV.Indexed2D
import CFDLean.Exec.PeriodicBurgers

/-! Equality of the periodic Burgers CFL fold with the common indexed cell-rate path. -/

namespace CFDLean.Exec.Mesh2D.PeriodicBurgers

open FV PeriodicMUSCL

variable {α : Type} {N : Nat} [Scalar α]

/-- Use the legacy integrated Burgers dissipation on the whole ordered pair of traces. -/
def faceRate (valid : α → Bool) : FaceRate (Mesh2D.Area α) α α :=
  fun area left right =>
    let value := dissipation area left right
    if valid left && valid right && valid value then some value else none

/-- Identify the rate and its acceptance check with the legacy dissipation at each stage face.
The trace equality is the input required from a reconstruction bound to the indexed view. -/
theorem faceRate_eqStageDissipations [LT α] [DecidableLT α]
    (grid : Grid α N) (seam : Periodic.SeamData α N) (mode : Mode) (one : α)
    (u : Values α (N * N)) (valid : α → Bool) (pair : Fin (2 * (N * N)) → α × α)
    (same : ∀ f, pair f = (PeriodicMUSCL.traces mode one grid seam u)[f])
    (f : Fin (2 * (N * N))) :
    let saved := (stageDissipations mode one grid seam u)[f]
    faceRate valid grid.interior[f].area (pair f).1 (pair f).2 =
      if valid saved.1 && valid saved.2.1 && valid saved.2.2 then some saved.2.2 else none := by
  dsimp only
  rw [same]
  simp only [stageDissipations, Fin.getElem_fin, Vector.getElem_ofFn]
  rfl

/-- Every stored coefficient contributes in the historical face order and is normalized by the
same twice-volume denominator. This equality uses the original arithmetic operations. -/
theorem localRates_eqGeneric (grid : Grid α N)
    (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (coefficients : Values α (2 * (N * N))) :
    let m := Indexed2D.mesh grid topology
    let indices := Indexed2D.cellIndex grid topology
    (cellRates (m := m) indices Scalar.two (Indexed2D.faceValues (fun f => coefficients[f]) Fin.elim0)).toArray =
      (localRates grid coefficients).toArray := by
  let m := Indexed2D.mesh grid topology
  let indices := Indexed2D.cellIndex grid topology
  let coefficient : m.Face → α := Indexed2D.faceValues (fun f => coefficients[f]) Fin.elim0
  let legacySums := Fin.foldl (2 * (N * N)) (fun (acc : Values α (N * N)) f =>
      let face := grid.interior[f]
      (acc.set face.owner (acc[face.owner] + coefficients[f])).set
        face.neighbor (acc[face.neighbor] + coefficients[f]))
    (Vector.replicate (N * N) 0)
  have sumsEq : (cellRateSums (m := m) indices coefficient).toArray = legacySums.toArray := by
    rw [cellRateSums_eq_fold]
    simpa only [Fin.foldl_zero, m, indices, coefficient, legacySums] using
      Indexed2D.incidenceFold_eq grid topology (· + ·) (· + ·) 0 (fun f => coefficients[f]) Fin.elim0
  change (cellRates (m := m) indices Scalar.two coefficient).toArray =
    (Vector.ofFn fun i : Fin (N * N) => legacySums[i] / (Scalar.two * grid.volume[i])).toArray
  apply Array.ext
  · simp [m]
  · intro j hLeft hRight
    have lj : j < m.cells.size := by simpa only [Vector.size_toArray] using hLeft
    have rj : j < N * N := by simpa only [Vector.size_toArray] using hRight
    have left := cellRates_get (m := m) indices Scalar.two coefficient ⟨j, lj⟩
    change (cellRates (m := m) indices Scalar.two coefficient).toArray[j] =
      (Vector.ofFn fun i : Fin (N * N) => legacySums[i] / (Scalar.two * grid.volume[i]))[j]
    rw [Vector.getElem_ofFn]
    erw [left]
    have sl : j < (cellRateSums (m := m) indices coefficient).toArray.size := by simpa using lj
    have sr : j < legacySums.toArray.size := by simpa using rj
    have same : (cellRateSums (m := m) indices coefficient).toArray[j]'sl = legacySums.toArray[j]'sr :=
      getElem_congr_coll sumsEq
    have cell : m.cells[j]'lj = (⟨j, rj⟩ : Fin (N * N)) := by
      change (Array.ofFn (id : Fin (N * N) → Fin (N * N)))[j]'lj = _
      rw [Array.getElem_ofFn]
      rfl
    change (cellRateSums (m := m) indices coefficient).toArray[j]'sl /
        (Scalar.two * grid.volume.get (m.cells[j]'lj)) =
          legacySums.toArray[j]'sr / (Scalar.two * grid.volume[j]'rj)
    rw [same, cell]
    rfl

/-- The legacy driver multiplies the maximum cell rate by its spacing after the ordered maximum. -/
theorem speed_eqGeneric [LT α] [DecidableLT α] (q : α) (rates : Values α (N * N)) :
    speed q rates = let result := maximumCellRate rates; (q * result.1, result.2) := rfl

end CFDLean.Exec.Mesh2D.PeriodicBurgers
