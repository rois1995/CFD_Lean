import CFDLean.Exec.FV.Periodic1D
import CFDLean.Exec.ReconstructedKernel

/-! Scalar traces on the periodic 1D cell space. -/

namespace CFDLean.Exec.FV.Periodic1D

variable {α : Type} {n : Nat} [Scalar α]
variable {width : Fin n → α} {unitArea : α}

def firstOrder : ScalarReconstruction (mesh width unitArea) :=
  fun values cell _ => values cell

def muscl (limit : α → α → α) : ScalarReconstruction (mesh width unitArea) :=
  fun values cell incidence =>
    let previous := prevIdx cell
    let next := nextIdx cell
    let backward := Scalar.two * width cell / (width previous + width cell) * (values cell - values previous)
    let forward := Scalar.two * width cell / (width cell + width next) * (values next - values cell)
    let halfSlope := limit backward forward / Scalar.two
    if incidence.2 then values cell + halfSlope else values cell - halfSlope

def wenoJS5 [∀ k, OfNat α k] (epsilon : α) : ScalarReconstruction (mesh width unitArea) :=
  fun values cell incidence =>
    let traces := wenoCell epsilon width values cell
    if incidence.2 then traces.2 else traces.1

end CFDLean.Exec.FV.Periodic1D
