import CFDLean.Exec.FV.CartesianWeno
import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalStage
import CFDLean.Exec.RealScalar

namespace CFDLean.Exec.FV.CartesianWeno

open Mesh2D (Area)

variable {α S : Type}

def archivedIntegrate (model : Model α (Area α) S) (flux : NumericalTransfer (Area α) S)
    (quadrature : Quadrature α) (area : Area α) (left right : _root_.Vector S 3) : S :=
  Fin.foldl 3 (fun total j => model.add total (model.scale quadrature[j].2 (flux area left[j] right[j]))) model.zero

theorem integrate_eq_archived (model : Model α (Area α) S) (flux : NumericalTransfer (Area α) S)
    (quadrature : Quadrature α) (area : Area α) (left right : _root_.Vector S 3) :
    integrate model flux quadrature area left right =
      archivedIntegrate model flux quadrature area left right := rfl

example (model : Model ℝ (Area ℝ) S) (flux : NumericalTransfer (Area ℝ) S)
    (quadrature : Quadrature ℝ) (area : Area ℝ) (left right : _root_.Vector S 3) :
    integrate model flux quadrature area left right =
      archivedIntegrate model flux quadrature area left right := integrate_eq_archived _ _ _ _ _ _

example (model : Model Float (Area Float) S) (flux : NumericalTransfer (Area Float) S)
    (quadrature : Quadrature Float) (area : Area Float) (left right : _root_.Vector S 3) :
    integrate model flux quadrature area left right =
      archivedIntegrate model flux quadrature area left right := integrate_eq_archived _ _ _ _ _ _

private def pointRetainsNegativeZero : Bool :=
  let model := CartesianEuler.model (1.5 : Float) Float.abs Float.sqrt max (fun _ => true)
  let zero := Float.ofBits 0x8000000000000000
  let t : CartesianEuler.State Float := #v[zero, 0, 0, 0]
  let kept := Contracts.EulerHO.integratePoint model #v[1] #v[t]
  let rounded := integratePoints model (fun _ : Fin 1 => 1) (fun _ => t)
  kept[0].toBits == zero.toBits && rounded[0].toBits == 0

#guard pointRetainsNegativeZero

end CFDLean.Exec.FV.CartesianWeno
