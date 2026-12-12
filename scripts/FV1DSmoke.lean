import CFDLean.Exec.NonuniformKernel

open CFDLean.Exec CFDLean.Exec.FV1D

def main : IO Unit := do
  let burgersOld : Array Float := #[1, -2, 4]
  let scalarModel : Model Float Float := burgers
  let scalarTransfer L R := FV.rusanov (scalarModel.toShared L (fun _ => true)) 0.5 () L R
  let scalar := FV.Periodic1D.advanceFirstOrderArray scalarModel.sub scalarModel.scale
    scalarTransfer 0.125 burgersOld (fun _ => 1)
  -- The periodic face transfers are 17/4, -7, and 41/4 in cell order.
  -- With dt/dx = 1/8 the exact dyadic updates are 7/4, -19/32, and 59/32.
  let expected : Array Float := #[1.75, -0.59375, 1.84375]
  unless scalar.map Float.toBits == expected.map Float.toBits do
    throw (IO.userError "Burgers dyadic smoke case differs from the independent expected words")
  let graded := nonuniformStepArray scalarModel 0.5 0.125 #[1, 2] burgersOld
  -- The missing final width falls back to zero. Its nonzero residual gives negative infinity.
  let gradedExpected : Array Float := #[1.75, -1.296875, -1 / 0]
  unless graded.map Float.toBits == gradedExpected.map Float.toBits do
    throw (IO.userError "Burgers width fallback differs from the independent expected words")
  let model := euler (1 : Float) 2 2 Float.abs Float.sqrt (fun a b => if a ≤ b then b else a)
  let old : Array (EulerState Float) := #[triple 1 2 3, triple 1 2 3]
  let result := FV.Periodic1D.advanceFirstOrderArray model.sub model.scale
    (fun L R => FV.rusanov (model.toShared L (fun _ => true)) 0.5 () L R) 0.125 old (fun _ => 1)
  unless result.size == 2 && result.all (fun u => u 0 == 1 && u 1 == 2 && u 2 == 3) do
    throw (IO.userError "Euler constant-state smoke case failed")
