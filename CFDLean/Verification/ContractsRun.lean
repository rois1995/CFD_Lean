import CFDLean.Exec.FV.Contracts.RunManifest

namespace CFDLean.Verification.ContractsRun

open Lean CFDLean.Exec CFDLean.Exec.FV.Contracts.Certification

private def coverage : IO Unit := do
  let db ← IO.ofExcept claimCatalog
  let registry ← IO.ofExcept db.getObj?
  let mut namesUsed := families.map fun f => f.binding.2.getString!
  let models : List CaseFile.Model := [.burgers, .euler 2, .advection 1]
  let meshes : List (FV1D.MeshOption Float) := [.uniform 1, .explicit #[1,1]]
  let limiters : List Limiter := [.none, .minmod, .mc, .superbee, .vanLeer, .vanAlbada]
  let recons : List (FV1D.ReconstructionOption Float) := [.firstOrder, .wenoJS5 1] ++ limiters.map .muscl
  for model in models do
    for mesh in meshes do
      for recon in recons do
        for time in [FV1D.TimeIntegrator.forwardEuler, .ssprk2, .ssprk3] do
          let path : Path := ⟨model, recon, time, mesh⟩
          let driverModel : FV1DDriver.Model := match model with
            | .burgers => .burgers | .advection _ => .advection | .euler _ => .euler
          unless legacyRefinementIds path == FV1DDriver.refinementIds driverModel recon time mesh do
            throw (IO.userError "legacy driver refinement IDs disagree")
          let expected : List Family := match mesh, model, recon, time with
            | .uniform _, .burgers, .muscl _, _ => [.musclDyadic]
            | .uniform _, .burgers, .firstOrder, .forwardEuler | .uniform _, .burgers, .firstOrder, .ssprk3 =>
              [.burgersDyadic, .burgersShadow]
            | .uniform _, .euler _, .firstOrder, .forwardEuler | .uniform _, .euler _, .firstOrder, .ssprk3 =>
              [.eulerDyadic]
            | _, _, _, _ => []
          unless available path == expected do throw (IO.userError "unexpected certificate families")
          for id in legacyRefinementIds path do
            let names := refinementNames path id
            namesUsed := names ++ namesUsed
            if names.isEmpty then throw (IO.userError s!"unbound FV refinement {id}")
            for name in names do
              let row ← IO.ofExcept (db.getObjVal? name)
              -- The driver retains E0-S while its shared statement has its own catalog binding.
              let expectedId := match id, name with
                | "E0-S", "uniformBurgersSchedule_refines" => "C3-UNIFORM"
                | _, _ => id
              unless (← IO.ofExcept (row.getObjValAs? String "id")) == expectedId do
                throw (IO.userError s!"incorrect catalog crosswalk {name}/{id}")
          namesUsed := conditionalNames path ++ namesUsed
          let _ ← IO.ofExcept (exactClaims path)
          unless collectionCapacity path none 4 none == 0 do throw (IO.userError "unrequested trace allocation")

  let registered := registry.toList.map Prod.fst
  let missing := namesUsed.eraseDups.filter (· ∉ registered)
  let unused := registered.filter (· ∉ namesUsed)
  unless missing.isEmpty && unused.isEmpty do
    throw (IO.userError s!"C2m registry differs from driver coverage (missing: {missing}, unused: {unused})")

private def savedWordControl : IO Unit := do
  let request ← IO.ofExcept (parseGuarantees
    "{\"schema_version\":1,\"methods\":{\"burgers-dyadic\":{\"precision\":64,\"width_budget\":\"1/100000\",\"error_budget\":\"1/100000\"}}}".toUTF8)
  let path : Path := ⟨.burgers, .firstOrder, .forwardEuler, .uniform (1/4)⟩
  let initial : Array Float := #[-1, 0, 1, 0.5]
  let dt : Float := 1/32
  let step := E1.Interval.Method.sharedStep .forwardEuler (1/4) dt
  let middle := step initial
  let final := step middle
  for corrupt in [false, true] do
    let collector ← collectGuarantees path (some request) 4 (some 2) (1/8) 1 initial (fun x => [x]) none
    collector.observe ⟨1, dt, dt, 1/8, false, initial, middle⟩
    let input := if corrupt then middle.modify 0 (fun x => Float.ofBits (x.toBits ^^^ 1)) else middle
    collector.observe ⟨2, 2*dt, dt, 1/8, true, input, final⟩
    let claims ← collector.finish 2 []
    let results ← IO.ofExcept (claims.getObjVal? "results")
    let row ← IO.ofExcept (results.getObjVal? "burgers-dyadic")
    let status ← IO.ofExcept (row.getObjValAs? String "status")
    let prefixes ← IO.ofExcept (row.getObjValAs? (Array Json) "prefixes")
    if corrupt then
      let reason ← IO.ofExcept (row.getObjValAs? String "reason")
      let index ← IO.ofExcept (row.getObjValAs? Nat "first_rejection")
      unless status == "rejected" && reason == "word-binding" && index == 2 && prefixes.isEmpty do
        throw (IO.userError "the manifest did not reject a changed saved word at prefix two")
    else
      unless status == "accepted" && prefixes.size == 3 do
        throw (IO.userError "the unmodified two-step trajectory was not certified")

#eval coverage
#eval savedWordControl

end CFDLean.Verification.ContractsRun
