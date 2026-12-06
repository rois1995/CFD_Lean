import CFDLean.Exec.PeriodicMesh2D
import CFDLean.Exec.FV.Periodic2DRates

namespace CFDLean.Exec.Mesh2D.PeriodicMUSCL

open PeriodicMesh2D
open scoped BigOperators

private theorem readRateFold {X : Type} (read : X → ℝ) (base : X)
    (n : Nat) (step : X → Fin n → X) (changeAt : Fin n → ℝ)
    (readStep : ∀ values f, read (step values f) = read values + changeAt f) :
    read (Fin.foldl n step base) = read base + ∑ f, changeAt f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, readStep, Fin.sum_univ_castSucc, ← add_assoc]
    congr 1
    exact ih _ _ (fun values f => readStep values f.castSucc)

private theorem localRateIncidenceSum {n ni : Nat}
    (records : Mesh ℝ n ni 0) (coefficient : Fin ni → ℝ) (cell : Fin n) :
    let sums := Fin.foldl ni (fun (values : Values ℝ n) f =>
      let face := records.interior[f]
      (values.set face.owner (values[face.owner] + coefficient f)).set
        face.neighbor (values[face.neighbor] + coefficient f)) (_root_.Vector.replicate n 0)
    sums[cell] =
      ∑ f : Fin ni, ((if records.interior[f].owner = cell then coefficient f else 0) +
        (if records.interior[f].neighbor = cell then coefficient f else 0)) := by
  dsimp only
  let read (v : Values ℝ n) := v[cell]
  change read _ = _
  rw [readRateFold read _ ni _ (fun f => (if records.interior[f].owner = cell then coefficient f else 0) +
    (if records.interior[f].neighbor = cell then coefficient f else 0))]
  · simp [read]
  · intro values f
    have distinct := records.interior[f].distinct
    by_cases owner : records.interior[f].owner = cell <;>
      by_cases other : records.interior[f].neighbor = cell
    · exact (distinct (owner.trans other.symm)).elim
    all_goals
      simp only [Fin.getElem_fin] at owner other
      simp [read, ← Fin.ext_iff, owner, other]

private theorem directionalIncidenceSum {N : ℕ}
    (rate : Fin 2 → ℝ) (cell : Cell N) :
    (∑ face : Face N,
      ((if face.2 = cell then rate face.1 else 0) +
      (if neighbor face.1 face.2 = cell then rate face.1 else 0))) =
      rate 0 + rate 0 + rate 1 + rate 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, ← Equiv.eq_symm_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp [Fin.sum_univ_two]
  ring

private theorem shearedRateArithmetic (q shear ax ay : ℝ) (hq : 0 < q) :
    let east := |ax * q + ay * (-(shear * q))|
    let north := |ax * 0 + ay * q|
    q * ((east + east + north + north) / (2 * (q * q))) =
      |ax - shear * ay| + |ay| := by
  dsimp only
  have east : ax * q + ay * (-(shear * q)) = (ax - shear * ay) * q := by ring
  rw [east, mul_zero, zero_add, abs_mul, abs_mul, abs_of_pos hq]
  field_simp
  ring

open CFDLean.Exec.FV

noncomputable section

/-- The integrated absolute normal speed for constant two-dimensional advection. -/
def projectedAdvectionRate (ax ay : ℝ) (area : ℝ × ℝ) : ℝ :=
  |ax * area.1 + ay * area.2|

private theorem localAdvectionRate {N : ℕ} (h : 2 ≤ N) (shear ax ay : ℝ)
    (i : Cell N) :
    let grid := Periodic.generate h (fun n => (n : ℝ)) shear
    let coefficient := _root_.Vector.ofFn fun f => projectedAdvectionRate ax ay grid.mesh.interior[f].area
    let q := PeriodicMesh2D.spacing N
    q * (PeriodicBurgers.localRates grid.mesh coefficient)[cellIndex N i] =
      |ax - shear * ay| + |ay| := by
  let grid := Periodic.generate h (fun n => (n : ℝ)) shear
  let coefficient (f : Fin (2 * (N * N))) := projectedAdvectionRate ax ay grid.mesh.interior[f].area
  let q := PeriodicMesh2D.spacing N
  let directional (d : Fin 2) := projectedAdvectionRate ax ay (if d = 0 then (q, -(shear * q)) else (0, q))
  have areaEq (f : Face N) : coefficient (faceIndex N f) = directional f.1 := by
    obtain ⟨d,k⟩ := f
    simp [coefficient, grid, Periodic.generate, directional, q, PeriodicMesh2D.spacing]
  have volumeEq : grid.mesh.volume[cellIndex N i] = q * q := by
    simp [grid, Periodic.generate, q, PeriodicMesh2D.spacing]
  have ownerEq (f : Face N) : grid.mesh.interior[faceIndex N f].owner = cellIndex N f.2 := by
    obtain ⟨d,k⟩ := f
    simp [grid, Periodic.generate]
  have neighborEq (f : Face N) :
      grid.mesh.interior[faceIndex N f].neighbor = cellIndex N (neighbor f.1 f.2) := by
    obtain ⟨d,k⟩ := f
    simp [grid, Periodic.generate]
  have normalized : (PeriodicBurgers.localRates grid.mesh (_root_.Vector.ofFn coefficient))[cellIndex N i] =
       (directional 0 + directional 0 + directional 1 + directional 1) / (2 * (q * q)) := by
    have readFn {n : Nat} (field : Fin n → ℝ) (j : Fin n) : (_root_.Vector.ofFn field)[j] = field j := by
      change (_root_.Vector.ofFn field)[j.val] = field j
      rw [Vector.getElem_ofFn]
    simp only [PeriodicBurgers.localRates, readFn, volumeEq]
    rw [localRateIncidenceSum]
    congr 1
    rw [← (faceIndex N).sum_comp]
    simp only [ownerEq, neighborEq, (cellIndex N).injective.eq_iff, areaEq]
    exact directionalIncidenceSum directional i
  change q * (PeriodicBurgers.localRates grid.mesh (_root_.Vector.ofFn coefficient))[cellIndex N i] = _
  rw [normalized]
  have posN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 < q := by simpa [q, PeriodicMesh2D.spacing] using posN
  simpa [directional, projectedAdvectionRate] using shearedRateArithmetic q shear ax ay hq

/-- On the sheared lattice the shared normalized rate is constant, and scaling by the
logical spacing recovers the advection driver's logical speed over the reals. -/
theorem advectionRate_eqGeneric {N : ℕ} (h : 2 ≤ N) (shear ax ay : ℝ)
    (topology : Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (cell : Cell N) :
    let grid := Periodic.generate h (fun n => (n : ℝ)) shear
    let m := Indexed2D.mesh grid.mesh topology
    let indices := Indexed2D.cellIndex grid.mesh topology
    let coefficient := Indexed2D.faceValues
      (fun f => projectedAdvectionRate ax ay grid.mesh.interior[f].area) Fin.elim0
    let rates := cellRates (m := m) indices Scalar.two coefficient
    let i := indices.slot (cellIndex N cell)
    PeriodicMesh2D.spacing N * rates[i] = |ax - shear * ay| + |ay| := by
  let grid := Periodic.generate h (fun n => (n : ℝ)) shear
  let m := Indexed2D.mesh grid.mesh topology
  let indices := Indexed2D.cellIndex grid.mesh topology
  let i := cellIndex N cell
  let coefficient (f : Fin (2 * (N * N))) := projectedAdvectionRate ax ay grid.mesh.interior[f].area
  let faces := Indexed2D.faceValues coefficient Fin.elim0
  let columns := _root_.Vector.ofFn coefficient
  have column (f : Fin (2 * (N * N))) : columns[f] = coefficient f := by
    change (_root_.Vector.ofFn coefficient)[f.val] = coefficient f
    rw [Vector.getElem_ofFn]
  have outputs : (cellRates (m := m) indices Scalar.two faces).toArray =
      (PeriodicBurgers.localRates grid.mesh columns).toArray := by
    simpa only [column] using PeriodicBurgers.localRates_eqGeneric grid.mesh topology columns
  have readSlot : (cellRates (m := m) indices Scalar.two faces)[indices.slot i] =
      (PeriodicBurgers.localRates grid.mesh columns)[i] := by
    change (cellRates (m := m) indices Scalar.two faces).toArray[i.val]'(
      (by rw [Vector.size_toArray]; exact (indices.slot i).isLt)) =
      (PeriodicBurgers.localRates grid.mesh columns).toArray[i.val]'(by simp)
    exact getElem_congr_coll outputs
  change PeriodicMesh2D.spacing N * (cellRates (m := m) indices Scalar.two faces)[indices.slot i] = _
  rw [readSlot]
  exact localAdvectionRate h shear ax ay cell

private theorem constantFold (rate : ℝ) (n : Nat) (slot : Fin n → Nat) :
    Fin.foldl n (fun (best : ℝ × Nat) j => if best.1 < rate then (rate, slot j) else best)
      (rate, 0) = (rate, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldl_succ_last, ih]
    simp

private theorem maximumConstant {n : Nat} (nonempty : 0 < n) (rate : ℝ) (nonnegative : 0 ≤ rate) :
    maximumCellRate (_root_.Vector.replicate n rate) = (rate, 0) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have start : (if 0 < rate then (rate, (0 : Nat)) else (0, 0)) = (rate, 0) := by
    by_cases h : 0 < rate
    · simp [h]
    · have zero : rate = 0 := le_antisymm (le_of_not_gt h) nonnegative
      simp [zero]
  change Fin.foldl (n + 1) (fun best j =>
    if best.1 < (_root_.Vector.replicate (n + 1) rate)[j] then
      ((_root_.Vector.replicate (n + 1) rate)[j], j.val) else best) (0, 0) = _
  simp only [Fin.getElem_fin, Vector.getElem_replicate]
  rw [Fin.foldl_succ]
  simp only [Fin.val_zero, start]
  exact constantFold rate n (fun j => j.succ.val)

theorem advectionMaximumRate_eqGeneric {N : ℕ} (h : 2 ≤ N) (shear ax ay : ℝ)
    (topology : Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0) :
    let grid := Periodic.generate h (fun n => (n : ℝ)) shear
    let m := Indexed2D.mesh grid.mesh topology
    let indices := Indexed2D.cellIndex grid.mesh topology
    let coefficient := Indexed2D.faceValues
      (fun f => projectedAdvectionRate ax ay grid.mesh.interior[f].area) Fin.elim0
    let maximum := maximumCellRate (cellRates (m := m) indices Scalar.two coefficient)
    (PeriodicMesh2D.spacing N * maximum.1, maximum.2) = (|ax - shear * ay| + |ay|, 0) := by
  let grid := Periodic.generate h (fun n => (n : ℝ)) shear
  let m := Indexed2D.mesh grid.mesh topology
  let indices := Indexed2D.cellIndex grid.mesh topology
  let coefficient := Indexed2D.faceValues
    (fun f => projectedAdvectionRate ax ay grid.mesh.interior[f].area) Fin.elim0
  let q := PeriodicMesh2D.spacing N
  let logical := |ax - shear * ay| + |ay|
  have posN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 < q := by simpa [q, PeriodicMesh2D.spacing] using posN
  have nonempty : 0 < m.cells.size := by
    change 0 < (Array.ofFn (id : Fin (N * N) → Fin (N * N))).size
    simpa using Nat.mul_pos (show 0 < N by omega) (show 0 < N by omega)
  let rates := cellRates (m := m) indices Scalar.two coefficient
  have uniform : rates = _root_.Vector.replicate m.cells.size (logical / q) := by
    apply Vector.ext
    intro k hk
    have oldK : k < N * N := by simpa [m] using hk
    let cell := (cellIndex N).symm ⟨k, oldK⟩
    have slot : (indices.slot (cellIndex N cell)).val = k := by
      change ((cellIndex N) cell).val = k
      simp [cell]
    have rateEq : q * rates[k] = logical := by
      have witness := advectionRate_eqGeneric h shear ax ay topology cell
      change q * rates[(indices.slot (cellIndex N cell)).val] = logical at witness
      simpa only [slot] using witness
    simp only [Vector.getElem_replicate]
    apply (eq_div_iff (ne_of_gt hq)).mpr
    simpa only [mul_comm] using rateEq
  change (q * (maximumCellRate rates).1, (maximumCellRate rates).2) = (logical, 0)
  rw [uniform, maximumConstant nonempty _ (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hq.le)]
  change (q * (logical / q), (0 : Nat)) = (logical, 0)
  congr 1
  simpa only [mul_comm] using div_mul_cancel₀ logical (ne_of_gt hq)

end
end CFDLean.Exec.Mesh2D.PeriodicMUSCL
