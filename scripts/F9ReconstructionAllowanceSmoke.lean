import CFDLean.Exec.FV.Contracts.EulerHO.NativeReconstructionAllowance

open CFDLean.Exec.FV.Contracts.EulerHO

private def mean : Vector Rat 4 := #v[1, 0, 0, 2]
private def shift : Rat := 1 / 2^42

private def input (rho : Rat) : ReconstructionBudgetInput 2 :=
  ⟨mean, #v[1/2, 1/2], #v[#v[rho, 0, 0, 2], #v[rho, 0, 0, 2]]⟩

#guard ((input 1).evaluate (3/2) 160).constantReconstruction

private def displaced := input (1 + shift)

#guard (displaced.validate (3/2)).isOk
#guard !(displaced.evaluate (3/2) 160).constantReconstruction
#guard (((displaced.evaluate (3/2) 160).budget.result.toOption).any fun box => 0 < box.lo)
#guard !((input (1 + 1/2^30)).validate (3/2)).isOk
