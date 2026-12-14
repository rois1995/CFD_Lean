import CFDLean.Exec.FV.Contracts.C4CFL
import Lean.Data.Json

open CFDLean.Exec.FV.Periodic1D.AdvectionDiffusion
open scoped CFDLean.Exec.E1

private def observe {n : Nat} (old source : Fin n → ℚ) (a κ dt : ℚ) : Lean.Json :=
  let values := List.ofFn (step (1/2) a κ (fun _ => source) 0 dt old)
  Lean.Json.mkObj [("state", Lean.toJson (values.map toString)), ("amount", Lean.toJson (toString (values.sum / 2)))]

def main : IO Unit := do
  let pulse (i : Fin 3) : ℚ := if i.val == 0 then 1 else 0
  let source (i : Fin 3) : ℚ := (#[1/2, -1/4, 0] : Array ℚ)[i.val]!
  IO.println (Lean.Json.mkObj [
    ("joint_endpoint", observe pulse (fun _ => 0) (1/2) (1/8) (1/2)),
    ("reversed_velocity", observe pulse (fun _ => 0) (-1/2) (1/8) (1/2)),
    ("source", observe pulse source (1/2) (1/8) (1/2)),
    ("separate_cfl_passes", observe pulse (fun _ => 0) (1/2) (1/8) (3/4)),
    ("pure_convection", observe pulse (fun _ => 0) (1/2) 0 (1/2)),
    ("pure_diffusion", observe pulse (fun _ => 0) 0 (1/8) (1/2)),
    ("singleton", observe (n := 1) (fun _ => 2) (fun _ => 1/2) (1/2) (1/8) (1/2)),
    ("two_cells", observe (n := 2) (fun i => if i.val == 0 then 1 else 0) (fun _ => 0) (1/2) (1/8) (1/2)),
    ("zero_timestep", observe pulse source (1/2) (1/8) 0)]).compress
