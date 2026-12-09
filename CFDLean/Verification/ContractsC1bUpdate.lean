import CFDLean.Exec.FV.Contracts.EulerMinmodUpdate

namespace CFDLean.Verification.ContractsC1bUpdate

open CFDLean.Exec CFDLean.Exec.FV

private def absolute (x : Rat) := max x (-x)
private def width {n : Nat} (_ : Fin n) : Rat := 1
private def unitInterval (u : Rat) : Prop := 0 ≤ u ∧ u ≤ 1

private def f (u : Rat) := u*u*(3-2*u)
private def absDerivative (u : Rat) := absolute (6*u*(1-u))
private def rate (u v : Rat) :=
  max (1/4) (if min u v ≤ 1/2 ∧ 1/2 ≤ max u v then
      max (3/2) (max (absDerivative u) (absDerivative v))
    else max (absDerivative u) (absDerivative v))
private def nonlinear : Model Rat Rat Rat where
  zero := 0
  add := (· + ·)
  sub := (· - ·)
  scale := (· * ·)
  flux := fun a u => a * f u
  speed := fun a u v => absolute a * rate u v
  admissible := unitInterval
  testAdmissible := fun u => decide (0 ≤ u ∧ u ≤ 1)

-- The two traces are mean ± delta. Clipping gives a pair in [0,1] for every mean in [0,1].
private def boundedRecon {n : Nat} : ScalarReconstruction (Periodic1D.mesh (width (n := n)) 1) :=
  fun values c side =>
    let u := values c
    let room := min u (1-u)
    let delta := min room (max (-room) ((values (nextIdx c) - values (prevIdx c)) / 2))
    if side.2 then u + delta else u - delta

private def t2 := Periodic1D.advancePeriodic (width (n := 4)) 1 nonlinear (scalarComponents Rat)
  boundedRecon (fun i => #[i]) (rusanov nonlinear (1/2)) 0 (3/4) (#v[(0 : Rat), 1/2, 1, 1/2].get)

example : rate 0 0 = 1/4 ∧ rate 1 1 = 1/4 ∧ (3/4 : Rat) * (1/4+1/4) < 1/2 := by decide +kernel
example : let u := #v[(0 : Rat), 1/2, 1, 1/2].get
          boundedRecon u 1 (1,false) = 0 ∧ boundedRecon u 1 (1,true) = 1 ∧
          boundedRecon u 3 (3,false) = 1 ∧ boundedRecon u 3 (3,true) = 0 := by decide +kernel
example : t2 = #v[0, -(1/4), 1, 5/4] := by decide +kernel

example : rate 0 1 = 3/2 ∧ (3/4 : Rat)*(1/4 + 3/2) = 21/16 ∧
          (1 : Rat) < 21/16 := by decide +kernel

end CFDLean.Verification.ContractsC1bUpdate
