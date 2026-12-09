import CFDLean.Exec.FV.Contracts.InvariantDomain

/-! Exact rational controls for the shared first-order periodic assembly. -/

namespace CFDLean.Verification.ContractsC1

open CFDLean.Exec CFDLean.Exec.FV

private def intervalModel : Model Rat Rat Rat where
  zero := 0
  add := (· + ·)
  sub := (· - ·)
  scale := (· * ·)
  flux := (· * ·)
  speed := fun _ _ _ => 0
  admissible := fun u => 0 ≤ u ∧ u ≤ 1
  testAdmissible := fun u => decide (0 ≤ u ∧ u ≤ 1)

private def centeredStep {n : Nat} (u : _root_.Vector Rat n) :=
  Periodic1D.advancePeriodic (fun _ => 1) 1 intervalModel (scalarComponents Rat)
    firstOrder (fun i => #[i]) (rusanov intervalModel (1/2)) 0 (1/2) u.get

-- At λ=0 unequal physical fluxes violate the correction premise.
example : centeredStep #v[(1 : Rat), 0, 0] = #v[1, 1/4, -(1/4)] := by decide +kernel
example : centeredStep #v[(2/3 : Rat)] = #v[2/3] := by decide +kernel

end CFDLean.Verification.ContractsC1
