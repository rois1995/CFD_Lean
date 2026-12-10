import CFDLean.Exec.FV.Contracts.RunManifest

namespace CFDLean.Verification.ContractsRun

open Lean CFDLean.Exec CFDLean.Exec.FV.Contracts.Certification

private def coverage : IO Unit := do
  let db ← IO.ofExcept claimCatalog
  let models : List CaseFile.Model := [.burgers, .euler 2, .advection 1]
  let meshes : List (FV1D.MeshOption Float) := [.uniform 1, .explicit #[1,1]]
  let limiters : List Limiter := [.none, .minmod, .mc, .superbee, .vanLeer, .vanAlbada]
  let recons : List (FV1D.ReconstructionOption Float) := [.firstOrder, .wenoJS5 1] ++ limiters.map .muscl
  for model in models do
    for mesh in meshes do
      for recon in recons do
        for time in [FV1D.TimeIntegrator.forwardEuler, .ssprk2, .ssprk3] do
          let path : Path := ⟨model, recon, time, mesh⟩
          for id in legacyRefinementIds path do
            let names := refinementNames path id
            if names.isEmpty then throw (IO.userError s!"unbound FV refinement {id}")
            for name in names do
              let row ← IO.ofExcept (db.getObjVal? name)
              unless (← IO.ofExcept (row.getObjValAs? String "id")) == id do
                throw (IO.userError s!"incorrect catalog crosswalk {name}/{id}")
          let _ ← IO.ofExcept (exactClaims path)
          unless collectionCapacity path none 4 none == 0 do throw (IO.userError "unrequested trace allocation")

#eval coverage

end CFDLean.Verification.ContractsRun
