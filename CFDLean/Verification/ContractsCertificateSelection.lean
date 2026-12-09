import CFDLean.Exec.FV.Contracts.CertificateSelection

namespace CFDLean.Exec.FV.Contracts.Certification

example : available ⟨.burgers, .firstOrder, .forwardEuler, .uniform 0⟩ =
    [.burgersDyadic, .burgersShadow] := rfl
example : available ⟨.burgers, .firstOrder, .ssprk2, .uniform 1⟩ = [] := rfl
example : available ⟨.burgers, .muscl .vanLeer, .ssprk2, .uniform 1⟩ = [.musclDyadic] := rfl
example : available ⟨.euler 2, .firstOrder, .ssprk3, .uniform 1⟩ = [.eulerDyadic] := rfl
example : available ⟨.euler 2, .firstOrder, .ssprk3, .explicit #[1,1]⟩ = [] := rfl
example : available ⟨.advection 1, .firstOrder, .forwardEuler, .uniform 1⟩ = [] := rfl

example : unavailableReason ⟨.burgers, .firstOrder, .forwardEuler, .explicit #[1,1]⟩
    .burgersShadow = some "requires-uniform-mesh" := rfl
example : unavailableReason ⟨.euler 2, .muscl .minmod, .forwardEuler, .uniform 1⟩
    .eulerDyadic = some "requires-first-order-reconstruction" := rfl
example : legacyRefinementIds ⟨.burgers, .firstOrder, .forwardEuler, .uniform 1⟩ =
    ["FVA-B", "E0-S", "U-I"] := rfl

/-- Compare the two legacy production eligibility predicates across every selector class. -/
private def productionCoverage : Bool := Id.run do
  let models : List CaseFile.Model := [.burgers, .euler 2, .advection 1]
  let meshes : List (FV1D.MeshOption Float) := [.uniform 1, .explicit #[1,1]]
  let limiters : List Limiter := [.none, .minmod, .mc, .superbee, .vanLeer, .vanAlbada]
  let recons : List (FV1D.ReconstructionOption Float) :=
    [.firstOrder, .wenoJS5 1] ++ limiters.map .muscl
  for model in models do
    for mesh in meshes do
      for recon in recons do
        for time in [FV1D.TimeIntegrator.forwardEuler, .ssprk2, .ssprk3] do
          let families := available ⟨model, recon, time, mesh⟩
          let burgers := match model with | .burgers => true | _ => false
          let euler := match model with | .euler _ => true | _ => false
          if families.contains .musclDyadic != (E1.Interval.musclScopeReason burgers recon mesh).isNone ||
              families.contains .eulerDyadic != (E1.Interval.eulerScopeReason euler recon mesh time).isNone then
            return false
  return true

example : productionCoverage = true := by decide +kernel

end CFDLean.Exec.FV.Contracts.Certification
