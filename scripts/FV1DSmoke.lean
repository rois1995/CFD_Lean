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
  let graded := nonuniformStepArray scalarModel 0.5 0.125 #[1, 2, 4] burgersOld
  let gradedExpected : Array Float := #[1.75, -1.296875, 3.4609375]
  unless graded.map Float.toBits == gradedExpected.map Float.toBits do
    throw (IO.userError "Burgers graded step differs from the independent expected words")
  let short := nonuniformStepArray scalarModel 0.5 0.125 #[1, 2] burgersOld
  -- The missing final width falls back to zero. Its nonzero residual gives negative infinity.
  let shortExpected : Array Float := #[1.75, -1.296875, -1 / 0]
  unless short.map Float.toBits == shortExpected.map Float.toBits do
    throw (IO.userError "Burgers width fallback differs from the independent expected words")
  let model := euler (1 : Float) 2 2 Float.abs Float.sqrt (fun a b => if a ≤ b then b else a)
  let advance (dt : Float) (old : Array (EulerState Float)) :=
    FV.Periodic1D.advanceFirstOrderArray model.sub model.scale
      (fun L R => FV.rusanov (model.toShared L (fun _ => true)) 0.5 () L R) dt old (fun _ => 1)
  let words (states : Array (EulerState Float)) :=
    states.map (fun u => #[(u 0).toBits, (u 1).toBits, (u 2).toBits])
  unless (advance 0.125 #[]).isEmpty do
    throw (IO.userError "Euler empty-array smoke case failed")
  let singleton : Array (EulerState Float) := #[triple 1 2 3]
  unless words (advance 0.125 singleton) == words singleton do
    throw (IO.userError "Euler singleton smoke case failed")
  let wave (r : Float) := triple r r (2 + r / 2)
  -- The independent Euler control uses these same three exact dyadic updates.
  let expectedEuler := #[triple (35/16) (35/16) (99/32), triple (121/32) (121/32) (249/64),
    triple (257/32) (257/32) (385/64)]
  unless words (advance (1/16) #[wave 1, wave 4, wave 9]) == words expectedEuler do
    throw (IO.userError "Euler nonconstant step differs from the independent expected words")
