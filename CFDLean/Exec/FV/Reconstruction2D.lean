import CFDLean.Exec.FV.Indexed2D
import CFDLean.Exec.FV.Periodic2DRates
import CFDLean.Exec.LimiterKernel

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

/-- Adjacent cells in the direction normal to the selected Cartesian face. -/
@[inline] def directionalNeighbors (cell : Fin (N * N)) (face : Fin (2 * (N * N))) :
    Fin (N * N) × Fin (N * N) :=
  let horizontal := ((CFDLean.PeriodicMesh2D.faceIndex N).symm face).1 == 0
  let cells := CFDLean.PeriodicMesh2D.cellIndex N
  let (row, column) := cells.symm cell
  let before := if horizontal then cells (row, prevIdx column) else cells (prevIdx row, column)
  let after := if horizontal then cells (row, nextIdx column) else cells (nextIdx row, column)
  (before, after)

/-- Cartesian MUSCL reconstructs along each face normal using the shared 1D slope limiter. -/
def directional [ScalarSign α] (grid : Grid α N)
    (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (limiter : Limiter) : ScalarReconstruction (Indexed2D.mesh grid topology) :=
  fun values cell incidence =>
    match incidence with
    | .inr boundary => boundary.elim0
    | .inl (face, side) =>
      let (before, after) := directionalNeighbors cell face
      let center := values cell
      let increment := limiterSlope limiter (center - values before) (values after - center) / Scalar.two
      if side then center - increment else center + increment

/-- Evaluate the selected reconstruction at one oriented interior incidence. -/
theorem reconstruct_interior (g : Grid α N)
    (t : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (z : Mesh2D.Periodic.SeamData α N) (mode : Mode) (one : α)
    (u : Fin (N * N) → α) (f : Fin (2 * (N * N))) (side : Bool) :
    let i : Indexed2D.Incidence (2 * (N * N)) 0 := .inl (f, side)
    let k := Indexed2D.incidentCell g i
    let grad := rawGradient z u k
    let o := if side then z.offsets[f].2 else z.offsets[f].1
    reconstruct g t z mode one u k i = match mode with
      | .first => u k
      | .musclNone => u k + dotPair (scalePair one grad) o
      | .musclBJ => u k + dotPair (scalePair (barthJespersen one z u k grad) grad) o := by
  cases mode <;> cases side <;> rfl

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

end CFDLean.Exec.FV.Reconstruction2D
