import CFDLean.Exec.FV.Periodic1D
import CFDLean.Exec.ReconstructedKernel

/-! Scalar traces on the periodic 1D cell space. -/

namespace CFDLean.Exec.FV.Periodic1D

variable {α : Type} {n : Nat} [Scalar α]
variable {width : Fin n → α} {unitArea : α}

def _root_.CFDLean.Exec.FV.Internal.muscl1D (profile : Internal.ArithmeticProfile) (limit : α → α → α) :
    ScalarReconstruction (mesh width unitArea) :=
  let difference (cell : Fin n) (leftWidth rightWidth delta : α) :=
    if profile.unscaledDifferences then delta
    else Scalar.two * width cell / (leftWidth + rightWidth) * delta
  fun values cell incidence =>
    let previous := prevIdx cell
    let next := nextIdx cell
    let backward := difference cell (width previous) (width cell) (values cell - values previous)
    let forward := difference cell (width cell) (width next) (values next - values cell)
    let halfSlope := limit backward forward / Scalar.two
    if incidence.2 then values cell + halfSlope else values cell - halfSlope

def muscl (limit : α → α → α) : ScalarReconstruction (mesh width unitArea) :=
  Internal.muscl1D .canonical limit

def wenoJS5 [∀ k, OfNat α k] (epsilon : α) : ScalarReconstruction (mesh width unitArea) :=
  fun values cell incidence =>
    let traces := wenoCell epsilon width values cell
    if incidence.2 then traces.2 else traces.1

end CFDLean.Exec.FV.Periodic1D
