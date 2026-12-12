import CFDLean.Exec.FV.Periodic2DCompatibility

/-! Exact rational replay of the independent oracle through the indexed kernel. -/
namespace ReviewCases.PeriodicMUSCL

open CFDLean.Exec
open CFDLean.Exec.Mesh2D (Area Values)
open CFDLean.Exec.Mesh2D.PeriodicMUSCL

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
private def mesh := (Mesh2D.Periodic.generate sizeTwo (fun n => (n : Rat)) (1/2)).mesh
private def seam := Mesh2D.Periodic.generateSeam sizeTwo (fun n => (n : Rat)) (1/2)
private def initial : Values Rat 4 := #v[1, 3, 2, 7]
private def constant : Values Rat 4 := #v[9, 9, 9, 9]
private def velocity : Area Rat := (1, -1)
private def topology := FV.Periodic2D.generatedTopology 2 (fun n => (n : Rat)) (1/2)

private def mix : Rat → Values Rat 4 → Rat → Values Rat 4 → Values Rat 4 :=
  FV.Periodic2D.blendVectors mesh topology (FV.Periodic2D.advectionModel velocity)

private def run (mode : Mode) (method : FV1D.TimeIntegrator) (u : Values Rat 4) : Values Rat 4 :=
  let reconstruction := FV.Reconstruction2D.reconstruct mesh topology seam mode 1
  FV.Periodic2D.run mesh topology seam (FV.Periodic2D.advectionModel velocity) reconstruction
    (FV.upwind (dotPair velocity)) method 1 (1/8) u

private def step (mode : Mode) (u : Values Rat 4) :=
  run mode .forwardEuler u

private def second (mode : Mode) (u : Values Rat 4) :=
  run mode .ssprk2 u

private def third (mode : Mode) (u : Values Rat 4) :=
  run mode .ssprk3 u

private def amount (u : Values Rat 4) : Rat :=
  Fin.foldl 4 (fun sum i => sum + mesh.volume[i] * u[i]) 0

private def checkMode (mode : Mode) (fe rk2 rk3 : Array Rat) : IO Unit := do
  let u1 := step mode initial
  let u2 := step mode u1
  let w := mix (3/4) initial (1/4) u2
  let s2 := second mode initial
  let s3 := third mode initial
  unless u1.toArray == fe && s2.toArray == rk2 && s3.toArray == rk3 do
    throw (IO.userError "periodic MUSCL mode disagrees with the rational stage oracle")
  unless [u1, u2, w, step mode w, s2, s3].all (fun u => amount u == 13/4) do
    throw (IO.userError "periodic MUSCL stage changed the rational amount")
  let c1 := step mode constant
  let c2 := step mode c1
  let cw := mix (3/4) constant (1/4) c2
  unless [c1, c2, cw, step mode cw, second mode constant, third mode constant].all
      (fun u => u.toArray == constant.toArray) do
    throw (IO.userError "periodic MUSCL stage changed the constant state")

#eval checkMode .first
  #[2, 13/4, 29/8, 33/8]
  #[31/16, 3, 173/64, 343/64]
  #[1415/768, 2417/768, 1169/384, 1907/384]

#eval checkMode .musclNone
  #[3/2, 5, 3/2, 5]
  #[5/4, 4, 7/4, 6]
  #[4/3, 13/3, 5/3, 17/3]

#eval checkMode .musclBJ
  #[67/40, 33/8, 16/5, 4]
  #[1333/640, 31591/10240, 757/320, 55977/10240]
  #[747570041762437/444059380776960, 19333431103/5353144320, 58107805411/20386529280, 397689/81920]

private def checkLimitedStages : IO Unit := do
  let u1 := step .musclBJ initial
  let u2 := step .musclBJ u1
  let w := mix (3/4) initial (1/4) u2
  let readFactors (u : Values Rat 4) := Array.ofFn fun i : Fin 4 =>
    FV.Reconstruction2D.barthJespersen 1 seam u.get i (FV.Reconstruction2D.rawGradient seam u.get i)
  unless u2.toArray == #[1013/320, 16231/5120, 437/160, 20137/5120] &&
      w.toArray == #[1973/1280, 62311/20480, 1397/640, 127657/20480] do
    throw (IO.userError "periodic MUSCL U2 or W disagrees with the rational oracle")
  unless readFactors initial == #[0, 1, 2/5, 0] && readFactors u1 == #[0, 0, 1, 5/16] &&
      readFactors w == #[0, 30743/32673, 26272/82953, 0] do
    throw (IO.userError "periodic MUSCL stage factors disagree with the rational oracle")

#eval checkLimitedStages

end ReviewCases.PeriodicMUSCL
