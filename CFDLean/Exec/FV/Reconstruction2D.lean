import CFDLean.Exec.FV.Indexed2D
import CFDLean.Exec.FV.Periodic2DRates

/-! Indexed scalar reconstruction and component-independent seam geometry. -/

namespace CFDLean.Exec.FV.Reconstruction2D

open Mesh2D (Area Values)
open Mesh2D.PeriodicMUSCL (Mode Grid incidences dotPair scalePair solve minScalar maxFour minFour candidate)

variable {α : Type} {N : Nat} [Scalar α]

/-- Solve the local gradient using the two directed stencil samples of LR-A1. -/
def rawGradient (seam : Mesh2D.Periodic.SeamData α N) (values : Fin (N * N) → α)
    (cell : Fin (N * N)) : Area α :=
  let samples := seam.samples[cell]
  let rows := seam.displacements[cell]
  solve rows.1 rows.2 (values samples.1 - values cell) (values samples.2 - values cell)

variable [LT α] [DecidableLT α]

/-- Use the legacy four-face extrema tree with the separate offsets of the seam incidences. -/
def barthJespersen (one : α) (seam : Mesh2D.Periodic.SeamData α N)
    (values : Fin (N * N) → α) (cell : Fin (N * N)) (gradient : Area α) : α :=
  let inc := incidences seam cell
  let adjacent := fun j => values (inc j).1
  let lo := minScalar (values cell) (minFour adjacent)
  let hi := Scalar.max (values cell) (maxFour adjacent)
  minFour fun j => candidate one lo (values cell) hi (dotPair gradient (inc j).2)

private def offset (seam : Mesh2D.Periodic.SeamData α N) :
    Indexed2D.Incidence (2 * (N * N)) 0 → Area α
  | .inl (f, false) => seam.offsets[f].1
  | .inl (f, true) => seam.offsets[f].2
  | .inr f => f.elim0

private def reconstructWith (grid : Grid α N)
    (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (seam : Mesh2D.Periodic.SeamData α N)
    (factor : (Fin (N * N) → α) → Fin (N * N) → Area α → α) :
    ScalarReconstruction (Indexed2D.mesh grid topology) :=
  fun values cell side =>
    let gradient := rawGradient seam values cell
    let limited := scalePair (factor values cell gradient) gradient
    values cell + dotPair limited (offset seam side)

def reconstruct (grid : Grid α N) (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (seam : Mesh2D.Periodic.SeamData α N) (mode : Mode) (one : α) :
    ScalarReconstruction (Indexed2D.mesh grid topology) :=
  match mode with
  | .first => firstOrder
  | .musclNone => reconstructWith grid topology seam (fun _ _ _ => one)
  | .musclBJ => reconstructWith grid topology seam (barthJespersen one seam)

def supplied (grid : Grid α N) (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (seam : Mesh2D.Periodic.SeamData α N) (factor : Fin (N * N) → α) :
    ScalarReconstruction (Indexed2D.mesh grid topology) :=
  reconstructWith grid topology seam (fun _ cell _ => factor cell)

/-- Zero supplied factors select the cell mean when the scalar operations respect zero. -/
theorem supplied_zero (grid : Grid α N) (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (seam : Mesh2D.Periodic.SeamData α N) (one : α)
    (zeroMul : ∀ a : α, 0 * a = 0) (addZero : ∀ a : α, a + 0 = a) :
    supplied grid topology seam (fun _ => 0) = reconstruct grid topology seam .first one := by
  funext values cell side
  simp only [supplied, reconstruct, reconstructWith, firstOrder, scalePair, dotPair, zeroMul, addZero]

/-- Include both gradient sample cells and all limiter cells in the variable-map stencil. -/
def stencilCells (seam : Mesh2D.Periodic.SeamData α N) (i : Fin (N * N)) : Array (Fin (N * N)) :=
  let points := seam.samples[i]
  #[i, points.1, points.2] ++ Array.ofFn fun j : Fin 4 => (incidences seam i j).1

private theorem readFn {X : Type} {n : Nat} (field : Fin n → X) (i : Fin n) :
    (Vector.ofFn field)[i] = field i := by
  change (Vector.ofFn field)[i.val] = field i
  rw [Vector.getElem_ofFn]

omit [LT α] [DecidableLT α] in
theorem rawGradients_eqGeneric (seam : Mesh2D.Periodic.SeamData α N)
    (u : Values α (N * N)) (i : Fin (N * N)) :
    (Mesh2D.PeriodicMUSCL.rawGradients seam u)[i] = rawGradient seam (fun j => u[j]) i := by
  rw [Mesh2D.PeriodicMUSCL.rawGradients, readFn]
  rfl

theorem factors_eqGeneric (one : α) (seam : Mesh2D.Periodic.SeamData α N)
    (u : Values α (N * N)) (i : Fin (N * N)) :
    (Mesh2D.PeriodicMUSCL.factors one seam u (Mesh2D.PeriodicMUSCL.rawGradients seam u))[i] =
      barthJespersen one seam (fun j => u[j]) i (rawGradient seam (fun j => u[j]) i) := by
  rw [Mesh2D.PeriodicMUSCL.factors, readFn, rawGradients_eqGeneric]
  rfl

theorem reconstruct_eq_legacy (grid : Grid α N)
    (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (seam : Mesh2D.Periodic.SeamData α N) (mode : Mode) (one : α)
    (u : Values α (N * N)) (face : Fin (2 * (N * N))) (side : Bool) :
    let i := Sum.inl (face, side)
    let cell := Indexed2D.incidentCell grid i
    let pair := (Mesh2D.PeriodicMUSCL.traces mode one grid seam u)[face]
    reconstruct grid topology seam mode one (fun j => u[j]) cell i =
      if side then pair.2 else pair.1 := by
  cases mode <;> cases side <;>
    simp only [reconstruct, firstOrder, reconstructWith, offset, Indexed2D.incidentCell,
      Mesh2D.PeriodicMUSCL.traces, readFn, factors_eqGeneric, rawGradients_eqGeneric]
  all_goals rfl

omit [LT α] [DecidableLT α] in
theorem supplied_eq_legacy (grid : Grid α N)
    (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (seam : Mesh2D.Periodic.SeamData α N)
    (factors u : Values α (N * N)) (face : Fin (2 * (N * N))) (side : Bool) :
    let i := Sum.inl (face, side)
    let cell := Indexed2D.incidentCell grid i
    let pair := (Mesh2D.PeriodicBurgers.tracesWith grid seam factors u)[face]
    supplied grid topology seam (fun j => factors[j]) (fun j => u[j]) cell i =
      if side then pair.2 else pair.1 := by
  cases side <;>
    simp only [supplied, reconstructWith, offset, Indexed2D.incidentCell,
      Mesh2D.PeriodicBurgers.tracesWith, readFn, rawGradients_eqGeneric]
  all_goals rfl

/-- The selected scalar instance gives the same ordered pair used by the legacy flux
and stage dissipation on each interior face. -/
theorem traces_eqGeneric (grid : Grid α N)
    (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (seam : Mesh2D.Periodic.SeamData α N) (mode : Mode) (one : α)
    (model : Model α (Area α) α) (hMap : model.variableMap = none)
    (hValid : model.testAdmissible = fun _ => true)
    (u : Values α (N * N)) (face : Fin (2 * (N * N))) :
    let m := Indexed2D.mesh grid topology
    let traces := lift (m := m) model (scalarComponents α) (reconstruct grid topology seam mode one)
      (stencilCells seam) (Indexed2D.cellIndex grid topology) (Indexed2D.incidenceIndex grid topology)
      (fun j => u[j])
    facePair (m := m) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) () traces (.inl face) =
      (Mesh2D.PeriodicMUSCL.traces mode one grid seam u)[face] := by
  let m := Indexed2D.mesh grid topology
  let reconstruction := reconstruct grid topology seam mode one
  let cells := Indexed2D.cellIndex grid topology
  let sides := Indexed2D.incidenceIndex grid topology
  let values (j : Fin (N * N)) := u[j]
  let traces := lift (m := m) model (scalarComponents α) reconstruction (stencilCells seam) cells sides values
  let legacy := (Mesh2D.PeriodicMUSCL.traces mode one grid seam u)[face]
  have sideEq (side : Bool) : traces (.inl (face, side)) =
      if side then legacy.2 else legacy.1 := by
    exact (lift_scalar (m := m) model reconstruction (stencilCells seam) cells sides values
      (.inl (face, side)) hMap hValid).trans (reconstruct_eq_legacy grid topology seam mode one u face side)
  change (traces (.inl (face, false)), traces (.inl (face, true))) = legacy
  rw [sideEq false, sideEq true]
  rfl

/-- The rate observer reads the same ordered lifted traces as the legacy stage dissipation. -/
theorem stageDissipations_eqGeneric (grid : Grid α N)
    (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (seam : Mesh2D.Periodic.SeamData α N) (mode : Mode) (one : α)
    (model : Model α (Area α) α) (hMap : model.variableMap = none)
    (hValid : model.testAdmissible = fun _ => true) (valid : α → Bool)
    (u : Values α (N * N)) (face : Fin (2 * (N * N))) :
    let m := Indexed2D.mesh grid topology
    let traces := lift (m := m) model (scalarComponents α) (reconstruct grid topology seam mode one)
      (stencilCells seam) (Indexed2D.cellIndex grid topology) (Indexed2D.incidenceIndex grid topology)
      (fun j => u[j])
    let pair := facePair (m := m) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) () traces (.inl face)
    let saved := (Mesh2D.PeriodicBurgers.stageDissipations mode one grid seam u)[face]
    Mesh2D.PeriodicBurgers.faceRate valid grid.interior[face].area pair.1 pair.2 =
      if valid saved.1 && valid saved.2.1 && valid saved.2.2 then some saved.2.2 else none := by
  apply Mesh2D.PeriodicBurgers.faceRate_eqStageDissipations
  exact traces_eqGeneric grid topology seam mode one model hMap hValid u

end CFDLean.Exec.FV.Reconstruction2D
