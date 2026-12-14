import CFDLean.Exec.E1.ExactStep
import CFDLean.Exec.FV.Contracts.EulerMinmodTraces

namespace CFDLean.Verification.ContractsC1bTraces

open CFDLean.Exec CFDLean.Exec.FV
open scoped CFDLean.Exec.E1

private abbrev State := Fin 3 → ℚ
private def values : Fin 3 → State := #v[
  #v[(1/2 : ℚ), 0, 1/100].get, #v[(1 : ℚ), 1, 51/100].get, #v[(3/2 : ℚ), 2, 135/100].get].get

-- The Euler trace guard only evaluates density and pressure.
private def traces {n : ℕ} (u : Fin n → State) (c : Fin n) (side : Bool) :=
  _root_.Vector.ofFn <| lift (m := Periodic1D.mesh (fun _ : Fin n => (1 : ℚ)) 1)
    (Instances.euler 2 id) (conservedComponents ℚ 3) (Periodic1D.muscl Scalar.minmod)
    (fun i => #[i]) (Periodic1D.cellIndex _ _) (Periodic1D.incidenceIndex _ _) u (c,side)

example : ∀ i, Instances.eulerAdmissible 2 (values i) := by
  unfold Instances.eulerAdmissible
  decide +kernel
example : let slope := EulerTraces.slope Scalar.minmod (values 0) (values 1) (values 2)
          FV1D.pressure 1 2 2 (EulerTraces.raw (values 1) slope).2 = -(7/50) := by decide +kernel
example : traces values 1 false = _root_.Vector.ofFn (values 1) ∧
          traces values 1 true = _root_.Vector.ofFn (values 1) := by decide +kernel

-- The increasing contact is centered on cell zero, across the periodic seam.
private def contact (r : ℚ) : State := #v[r, 2*r, 1+2*r].get
private def wave : Fin 3 → State := #v[contact 2, contact 3, contact 1].get
example : traces wave 0 false = _root_.Vector.ofFn (contact (3/2)) ∧
          traces wave 0 true = _root_.Vector.ofFn (contact (5/2)) := by decide +kernel
example : let u : Fin 1 → State := fun _ => contact 2
          traces u 0 false = _root_.Vector.ofFn (contact 2) ∧
          traces u 0 true = _root_.Vector.ofFn (contact 2) := by decide +kernel

private def profile (u : Fin 3 → State) (c : Fin 3) :=
  FV1D.eulerCell .minmod (0 : ℚ) (Instances.euler 2 id).testAdmissible (Array.replicate 3 1)
    (Array.ofFn u) (Fin.cast Array.size_ofFn.symm c)

example : _root_.Vector.ofFn (profile values 1).1 = _root_.Vector.ofFn (values 1) ∧
          _root_.Vector.ofFn (profile values 1).2 = _root_.Vector.ofFn (values 1) := by decide +kernel
example : _root_.Vector.ofFn (profile wave 0).1 = _root_.Vector.ofFn (contact (3/2)) ∧
          _root_.Vector.ofFn (profile wave 0).2 = _root_.Vector.ofFn (contact (5/2)) := by decide +kernel

end CFDLean.Verification.ContractsC1bTraces
