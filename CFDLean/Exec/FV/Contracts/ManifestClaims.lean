import CFDLean.Exec.FV.Contracts.GuaranteeRequest

namespace CFDLean.Exec.FV.Contracts.Certification

open Lean FV1D

/-- The catalog subset includes the complete kernel-printed statement and its hypotheses.
The verifier compares each embedded row with the catalog and the audited declaration. -/
def claimCatalog : Except String Json :=
  Json.parse (include_str "../../../../catalog/fv1d-guarantee-claims.json")

private def integratorClaim (s : TimeIntegrator) (fe rk2 rk3 : String) : String :=
  match s with
  | .forwardEuler => fe
  | .ssprk2 => rk2
  | .ssprk3 => rk3

/-- Select the applicable declaration when one legacy result ID groups several methods. -/
def refinementNames (p : Path) (id : String) : List String := Id.run do
  let select := integratorClaim p.time
  return match id with
  | "FVA-B" => ["burgers_stepArray_refines", "burgers_stepArray_eq_shared"]
  | "FVA-E" => ["euler_refines"]
  | "FVNA-F" => match p.model with
    | .burgers => ["burgers_nonuniform_refines"]
    | .euler _ => ["euler_nonuniform_refines"]
    | _ => []
  | "E0-S" => match p.model, p.reconstruction, p.mesh with
    | .burgers, .firstOrder, .uniform _ => ["uniformBurgersSchedule_refines"]
    | _, _, _ => []
  | "E0c-S" => [select "limiterEulerStepArray_refines" "limiterSsprk2StepArray_refines" "limiterSsprk3StepArray_refines"]
  | "FVNA-M" => [select "nuLimiterEulerStepArray_refines" "nuLimiterSsprk2StepArray_refines" "nuLimiterSsprk3StepArray_refines"]
  | "U-B1" => match p.reconstruction, p.time with
    | .wenoJS5 _, .ssprk2 => ["burgersWenoSsprk2_refines"]
    | .firstOrder, .ssprk2 => ["burgersNonuniformSsprk2_refines"]
    | .firstOrder, .ssprk3 => ["burgersNonuniformSsprk3_refines"]
    | _, _ => []
  | "B-F" => ["burgersWenoStep_refines"]
  | "B-3" => ["burgersWenoSsprk3_refines"]
  | "G-P" => ["edge_uniform"]
  | "E-F" => ["eulerReconstructedStep_refines"]
  | "U-S1" => match p.time with
    | .ssprk2 => ["eulerSsprk2Step_refines"]
    | .ssprk3 => ["eulerSsprk3Step_refines"]
    | .forwardEuler => []
  | "U-L2" => ["eulerMusclStep_refines"]
  | "U-I" => match p.model with
    | .burgers => ["burgersStep_shared_dispatch"]
    | .euler _ => ["eulerStep_dispatch"]
    | _ => []
  | _ => []

def conditionalNames (p : Path) : List String :=
  match p.model, p.reconstruction, p.time, p.mesh with
  | .burgers, .firstOrder, .forwardEuler, .uniform _ => ["burgers_step_bounds", "burgers_balance"]
  | .euler _, .firstOrder, .forwardEuler, .uniform _ => ["euler_step_admissible", "euler_balance"]
  | .euler _, .firstOrder, .ssprk2, .uniform _ => ["euler_ssprk2_admissible"]
  | .euler _, .firstOrder, .ssprk3, .uniform _ => ["euler_ssprk3_admissible"]
  | .euler _, .muscl .minmod, .forwardEuler, .uniform _ => ["euler_minmod_profile_domain", "euler_minmod_profile_admissible"]
  | .euler _, .muscl .minmod, _, .uniform _ => ["euler_minmod_profile_domain"]
  | .burgers, .muscl .minmod, .forwardEuler, .uniform _ => ["uniform_minmod_stable"]
  | .burgers, .muscl .minmod, .forwardEuler, .explicit _ => ["graded_minmod_stable"]
  | _, _, _, _ => []

def exactClaims (p : Path) : Except String Json := do
  let db ← claimCatalog
  let keys := (legacyRefinementIds p).flatMap (refinementNames p) ++ conditionalNames p
  let claims ← keys.mapM db.getObjVal?
  return Json.mkObj [("arithmetic", toJson "exact-real"), ("disposition", toJson "conditional"),
    ("legacy_refinement_ids", toJson (legacyRefinementIds p)), ("statements", toJson claims)]

end CFDLean.Exec.FV.Contracts.Certification
