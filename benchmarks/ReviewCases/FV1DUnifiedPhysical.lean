import CFDLean.Exec.FV1DUnifiedSSP

/-! Native Euler controls with physical sound speed on a graded mesh.
Print binary64 bit patterns so the reference check sees full precision. -/

namespace ReviewCases.FV1DUnifiedPhysical

open CFDLean.Exec
open CFDLean.Exec.FV1D

private def widths : Array Float := #[1, 1.5, 1, 0.5]
private def initial : Array (EulerState Float) :=
  #[triple 1 (1/8) 1, triple (5/4) (1/5) (9/8),
    triple 1 (1/7) (5/4), triple (3/4) (-1/16) (7/8)]

private def valid (q : EulerState Float) : Bool := decide (0 < q 0 ∧ 0 < pressure 1 2 2 q)

private def step (method : ReconstructionOption Float) (integrator : TimeIntegrator) :=
  eulerStep method integrator (.explicit widths) 2 Float.sqrt valid (1/32) initial

private def emit (label : String) (u : Array (EulerState Float)) : IO Unit := do
  let values := u.toList.flatMap fun q => [q 0, q 1, q 2]
  if u.size != initial.size || !u.all valid || !values.all Float.isFinite then
    throw <| IO.userError s!"{label} produced invalid states"
  IO.println (String.intercalate " " (label :: values.map (fun x => toString x.toBits)))

def replay : IO Unit := do
  let traces := eulerSelectedPair (.muscl .vanLeer) valid widths initial ⟨0, by decide⟩
  if traces.1 0 == traces.2 0 then
    throw <| IO.userError "the physical-speed MUSCL control must have a nonzero density slope"
  emit "muscl-rk3" (step (.muscl .vanLeer) .ssprk3)
  emit "weno-rk2" (step (.wenoJS5 1) .ssprk2)

end ReviewCases.FV1DUnifiedPhysical

def main : IO Unit := ReviewCases.FV1DUnifiedPhysical.replay
