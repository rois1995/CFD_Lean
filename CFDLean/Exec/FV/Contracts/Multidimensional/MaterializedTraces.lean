import CFDLean.Exec.FV.Periodic2DCompatibility

namespace CFDLean.Exec.FV.Periodic2D

open Mesh2D (Area Values)
open Mesh2D.PeriodicMUSCL (Grid)
open Reconstruction2D (stencilCells)

variable {α : Type} {N : Nat}
variable (grid : Grid α N)
variable (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
variable (seam : Mesh2D.Periodic.SeamData α N)

/-- Give a stage consumer the materialized traces used by the ordinary prepared paths. -/
@[inline] def withStageTraces {X : Type} (model : Model α (Area α) α)
    (reconstruction : ScalarReconstruction (Indexed2D.mesh grid topology)) (u : Values α (N * N))
    (consume : Fixed2D.Trace grid topology α → X) : X :=
  let m := Indexed2D.mesh grid topology
  let stored := liftCells (m := m) model (scalarComponents α) reconstruction (stencilCells seam) u.get
  stored.use (Indexed2D.cellIndex grid topology) (Indexed2D.incidenceIndex grid topology) consume

theorem withStageTraces_eq {X : Type} (model : Model α (Area α) α)
    (reconstruction : ScalarReconstruction (Indexed2D.mesh grid topology)) (u : Values α (N * N))
    (consume : Fixed2D.Trace grid topology α → X) :
    withStageTraces grid topology seam model reconstruction u consume =
      consume (stageTraces grid topology seam model reconstruction u) := rfl

end CFDLean.Exec.FV.Periodic2D
