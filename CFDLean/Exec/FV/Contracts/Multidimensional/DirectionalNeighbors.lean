import CFDLean.Exec.FV.Reconstruction2D

namespace CFDLean.Exec.FV.Reconstruction2D

variable {N : Nat}

/-- Adjacent cells in the direction normal to the selected Cartesian face. -/
@[inline] def directionalNeighbors (cell : Fin (N * N)) (face : Fin (2 * (N * N))) :
    Fin (N * N) × Fin (N * N) :=
  let horizontal := ((CFDLean.PeriodicMesh2D.faceIndex N).symm face).1 == 0
  let cells := CFDLean.PeriodicMesh2D.cellIndex N
  let (row, column) := cells.symm cell
  let before := if horizontal then cells (row, prevIdx column) else cells (prevIdx row, column)
  let after := if horizontal then cells (row, nextIdx column) else cells (nextIdx row, column)
  (before, after)

end CFDLean.Exec.FV.Reconstruction2D
