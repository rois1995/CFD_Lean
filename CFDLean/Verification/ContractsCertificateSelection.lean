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

/-- The expected table is expressed as ordered prerequisites and does not consult the selector. -/
private def expectedReason (family : Family) (burgers euler uniform first muscl feOrThree : Bool) :
    Option String := Id.run do
  if !uniform then return some "requires-uniform-mesh"
  let isEuler := family == .eulerDyadic
  if isEuler && !euler then return some "requires-euler-model"
  if !isEuler && !burgers then return some "requires-burgers-model"
  if family == .musclDyadic then
    return if muscl then none else some "requires-muscl-reconstruction"
  if !first then return some "requires-first-order-reconstruction"
  return if feOrThree then none else some "requires-fe-or-ssprk3"

/-- Compare both production predicates and all four C2m reasons on every selector class. -/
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
          let uniform := match mesh with | .uniform _ => true | _ => false
          let first := match recon with | .firstOrder => true | _ => false
          let muscl := match recon with | .muscl _ => true | _ => false
          let feOrThree := match time with | .ssprk2 => false | _ => true
          for family in [Family.burgersDyadic, .musclDyadic, .eulerDyadic, .burgersShadow] do
            let expected := expectedReason family burgers euler uniform first muscl feOrThree
            if unavailableReason ⟨model, recon, time, mesh⟩ family != expected then return false
          if families.contains .musclDyadic != (E1.Interval.musclScopeReason burgers recon mesh).isNone ||
              families.contains .eulerDyadic != (E1.Interval.eulerScopeReason euler recon mesh time).isNone then
            return false
  return true

example : productionCoverage = true := by decide +kernel

end CFDLean.Exec.FV.Contracts.Certification
