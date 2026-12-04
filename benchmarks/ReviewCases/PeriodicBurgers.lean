import CFDLean.Exec.PeriodicBurgers

/-! Replay the frozen rational oracle against the production array kernel. -/
namespace ReviewCases.PeriodicBurgers

open CFDLean.Exec
open CFDLean.Exec.Mesh2D (Area Values)
open CFDLean.Exec.Mesh2D.PeriodicBurgers

local instance : Scalar Rat where
  abs x := if x < 0 then -x else x
  max x y := if x ≤ y then y else x
  two := 2
  half := 1/2
  third := 1/3
  twoThirds := 2/3
  quarter := 1/4
  threeQuarters := 3/4

private theorem sizeTwo : 2 ≤ 2 := le_rfl
private def grid (shear : Rat) := Mesh2D.Periodic.generate sizeTwo (fun n => (n : Rat)) shear
private def mesh := (grid (1/2)).mesh
private def seam := Mesh2D.Periodic.generateSeam sizeTwo (fun n => (n : Rat)) (1/2)
private def initial : Values Rat 4 := #v[-2, 0, -1, 4]
private def constant : Values Rat 4 := #v[-3, -3, -3, -3]

private def checkSeams : IO Unit := do
  let cases : List (Rat × Rat) := [(1/2, 17/4), (1, 0), (3/2, 7/4)]
  for (shear, expected) in cases do
    let mesh := (grid shear).mesh
    let (x, y) := mesh.interior[3].area
    unless flux (x, y) 4 (-2) == expected &&
        flux (-x, -y) (-2) 4 == -expected &&
        flux mesh.interior[7].area 4 (-2) == 17/2 do
      throw (IO.userError s!"periodic Burgers seam disagrees with the rational oracle at shear {shear}")

private def checkMode (mode : Mesh2D.PeriodicMUSCL.Mode) (fe : Array Rat) (rk2 rk3 : Rat) :
    IO Unit := do
  let step := forwardEuler mode 1 mesh seam (1/32)
  let second := ssprk2 mode 1 mesh seam (1/32)
  let third := ssprk3 mode 1 mesh seam (1/32)
  let u1 := step initial
  let u2 := step u1
  let w := Mesh2D.PeriodicMUSCL.blend (3/4) initial (1/4) u2
  let s2 := second initial
  let s3 := third initial
  unless u1.toArray == fe && s2[1] == rk2 && s3[1] == rk3 do
    throw (IO.userError "periodic Burgers step disagrees with the rational oracle")
  let amount (u : Values Rat 4) := Fin.foldl 4 (fun sum i => sum + mesh.volume[i] * u[i]) 0
  unless [u1, u2, w, step w, s2, s3].all (fun u => amount u == 1/4) do
    throw (IO.userError "periodic Burgers stage changed the rational amount")
  let c1 := step constant
  let c2 := step c1
  let cw := Mesh2D.PeriodicMUSCL.blend (3/4) constant (1/4) c2
  unless [c1, c2, cw, step cw, second constant, third constant].all (· == constant) do
    throw (IO.userError "periodic Burgers stage changed a constant field")

#eval checkSeams
#eval checkMode .first #[-7/4, 7/8, -1/2, 19/8] (977/2048) (294434837/536870912)
#eval checkMode .musclNone #[-51/32, 5/16, -43/64, 189/64] (49635/262144) (693146373595/3298534883328)
#eval checkMode .musclBJ #[-139/80, 7/8, -77/160, 75/32] (300379/655360)
  (9371940566110156751/17549579968839680000)

end ReviewCases.PeriodicBurgers
