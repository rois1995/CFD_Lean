import CFDLean.Exec.FV.Periodic2DCompatibility

/-! Replay the frozen rational oracle against the production array kernel. -/
namespace ReviewCases.PeriodicBurgers

open CFDLean.Exec
open CFDLean.Exec.Mesh2D (Area Values)
open CFDLean.Exec.Mesh2D.PeriodicBurgers (dissipation)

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
private def topology (shear : Rat) := FV.Periodic2D.generatedTopology 2 (fun n => (n : Rat)) shear
private def mesh := (grid (1/2)).mesh
private def seamAt (shear : Rat) := Mesh2D.Periodic.generateSeam sizeTwo (fun n => (n : Rat)) shear
private def seam := seamAt (1/2)
private def dt : Rat := 1/32
private def initial : Values Rat 4 := #v[-2, 0, -1, 4]
private def constant : Values Rat 4 := #v[-3, -3, -3, -3]

private def checkSeams : IO Unit := do
  let cases : List (Rat × Rat) := [(1/2, 17/4), (1, 0), (3/2, 7/4)]
  for (shear, expected) in cases do
    let mesh := (grid shear).mesh
    let (x, y) := mesh.interior[3].area
    let flux := FV.Periodic2D.burgersTransfer (α := Rat)
    unless flux (x, y) 4 (-2) == expected &&
        flux (-x, -y) (-2) 4 == -expected &&
        flux mesh.interior[7].area 4 (-2) == 17/2 do
      throw (IO.userError s!"periodic Burgers seam disagrees with the rational oracle at shear {shear}")

private def solverStep (mode : Mesh2D.PeriodicMUSCL.Mode) (method : FV1D.TimeIntegrator)
    (u : Values Rat 4) : Values Rat 4 :=
  let topology := topology (1/2)
  let reconstruction := FV.Reconstruction2D.reconstruct mesh topology seam mode 1
  FV.Periodic2D.run mesh topology seam FV.Periodic2D.burgersModel reconstruction FV.Periodic2D.burgersTransfer method 1 dt u

private def modeStep (grid : Mesh2D.PeriodicMUSCL.Grid Rat 2) (topology : FV.Indexed2D.Topology Rat 4 8 0)
    (seam : Mesh2D.Periodic.SeamData Rat 2) (mode : Mesh2D.PeriodicMUSCL.Mode) : Values Rat 4 → Values Rat 4 :=
  FV.Periodic2D.step grid topology seam FV.Periodic2D.burgersModel
    (FV.Reconstruction2D.reconstruct grid topology seam mode 1) FV.Periodic2D.burgersTransfer 1 dt

private def suppliedStep (grid : Mesh2D.PeriodicMUSCL.Grid Rat 2) (topology : FV.Indexed2D.Topology Rat 4 8 0)
    (seam : Mesh2D.Periodic.SeamData Rat 2) (factors : Values Rat 4) : Values Rat 4 → Values Rat 4 :=
  FV.Periodic2D.step grid topology seam FV.Periodic2D.burgersModel
    (FV.Reconstruction2D.supplied grid topology seam factors.get) FV.Periodic2D.burgersTransfer 1 dt

private def inside (grid : Mesh2D.PeriodicMUSCL.Grid Rat 2)
    (topology : FV.Indexed2D.Topology Rat 4 8 0) (seam : Mesh2D.Periodic.SeamData Rat 2)
    (reconstruction : FV.ScalarReconstruction (FV.Indexed2D.mesh grid topology)) (u : Values Rat 4) :
    Values Rat 8 :=
  (FV.Fixed2D.faceArrays grid topology FV.Periodic2D.burgersTransfer
    (FV.Periodic2D.stageTraces grid topology seam FV.Periodic2D.burgersModel reconstruction u)
    (Vector.ofFn Fin.elim0)).1

private def limiterFactors (seam : Mesh2D.Periodic.SeamData Rat 2) (u : Values Rat 4) :
    Values Rat 4 :=
  Vector.ofFn fun i => FV.Reconstruction2D.barthJespersen 1 seam u.get i
    (FV.Reconstruction2D.rawGradient seam u.get i)

private def mix : Rat → Values Rat 4 → Rat → Values Rat 4 → Values Rat 4 :=
  FV.Periodic2D.blendVectors mesh (topology (1/2)) FV.Periodic2D.burgersModel

private def schedule (method : FV1D.TimeIntegrator) (step : Values Rat 4 → Values Rat 4)
    (u : Values Rat 4) : Values Rat 4 :=
  FV1D.Compatibility.runLegacySchedule method step mix u

private def stages (step : Values Rat 4 → Values Rat 4) (u : Values Rat 4) :
    List (Values Rat 4) :=
  let u1 := step u
  let u2 := step u1
  let w := mix (3/4) u (1/4) u2
  [u1, u2, w, step w, schedule .ssprk2 step u, schedule .ssprk3 step u]

private def checkMode (mode : Mesh2D.PeriodicMUSCL.Mode) (fe : Array Rat) (rk2 rk3 : Rat) :
    IO Unit := do
  let u1 := solverStep mode .forwardEuler initial
  let s2 := solverStep mode .ssprk2 initial
  let s3 := solverStep mode .ssprk3 initial
  unless u1.toArray == fe && s2[1] == rk2 && s3[1] == rk3 do
    throw (IO.userError "periodic Burgers step disagrees with the rational oracle")

private def checkGrid (shear : Rat) : IO Unit := do
  let mesh := (grid shear).mesh
  let seam := seamAt shear
  let topology := topology shear
  let amount (u : Values Rat 4) := Fin.foldl 4 (fun sum i => sum + mesh.volume[i] * u[i]) 0
  for mode in [Mesh2D.PeriodicMUSCL.Mode.first, .musclNone, .musclBJ] do
    let step := modeStep mesh topology seam mode
    unless (stages step initial).all (fun u => amount u == 1/4) do
      throw (IO.userError s!"periodic Burgers stage changed the rational amount at shear {shear}")
    unless (stages step constant).all (· == constant) do
      throw (IO.userError s!"periodic Burgers stage changed a constant field at shear {shear}")
  let zero := Vector.replicate 4 (0 : Rat)
  let supplied := FV.Reconstruction2D.supplied mesh topology seam zero.get
  let first := FV.Reconstruction2D.reconstruct mesh topology seam .first 1
  unless inside mesh topology seam supplied initial == inside mesh topology seam first initial &&
      stages (suppliedStep mesh topology seam zero) initial ==
        stages (modeStep mesh topology seam .first) initial do
    throw (IO.userError s!"zero Burgers factors did not give first order at shear {shear}")

private def checkFreshFactors : IO Unit := do
  let factors := limiterFactors seam initial
  unless factors == #v[0, 1, 2/5, 0] do
    throw (IO.userError "initial Burgers factors disagree with the rational oracle")
  let stale := suppliedStep mesh (topology (1/2)) seam factors
  unless schedule .ssprk2 stale initial != solverStep .musclBJ .ssprk2 initial &&
      schedule .ssprk3 stale initial != solverStep .musclBJ .ssprk3 initial do
    throw (IO.userError "periodic Burgers SSP replay failed to detect stale initial factors")

private def cell (i : Fin 4) : Fin 4 := (#v[2, 0, 3, 1] : Values (Fin 4) 4)[i]
private def cellInv (i : Fin 4) : Fin 4 := (#v[1, 3, 0, 2] : Values (Fin 4) 4)[i]
private def faceInv (i : Fin 8) : Fin 8 := (#v[6, 1, 4, 0, 2, 7, 3, 5] : Values (Fin 8) 8)[i]

private theorem cell_leftInverse : ∀ i, cellInv (cell i) = i := by decide

private def checkRelabel (shear : Rat) : IO Unit := do
  let mesh := (grid shear).mesh
  let seam := seamAt shear
  let move (u : Values Rat 4) := Vector.ofFn fun i => u[cellInv i]
  let movedMesh : Mesh2D.PeriodicMUSCL.Grid Rat 2 := { mesh with
    volume := move mesh.volume
    interior := Vector.ofFn fun j =>
      let old := mesh.interior[faceInv j]
      ⟨cell old.owner, cell old.neighbor,
        fun h => old.distinct (by simpa only [cell_leftInverse] using congrArg cellInv h), old.area⟩ }
  let movedSeam : Mesh2D.Periodic.SeamData Rat 2 := {
    samples := Vector.ofFn fun i =>
      let (a, b) := seam.samples[cellInv i]
      (cell a, cell b)
    displacements := Vector.ofFn fun i => seam.displacements[cellInv i]
    offsets := Vector.ofFn fun j => seam.offsets[faceInv j] }
  let topology := topology shear
  let movedTopology := { topology with
    cellNodes := fun i => topology.cellNodes (cellInv i)
    faceEdges := fun
      | .inl i => topology.faceEdges (.inl (faceInv i))
      | .inr i => Fin.elim0 i }
  for mode in [Mesh2D.PeriodicMUSCL.Mode.first, .musclNone, .musclBJ] do
    let factors (u : Values Rat 4) := match mode with
      | .first => Vector.replicate 4 0
      | .musclNone => Vector.replicate 4 1
      | .musclBJ => limiterFactors seam u
    let movedStep (u : Values Rat 4) :=
      let original := Vector.ofFn fun i => u[cell i]
      suppliedStep movedMesh movedTopology movedSeam (move (factors original)) u
    let f := inside mesh topology seam (FV.Reconstruction2D.reconstruct mesh topology seam mode 1) initial
    let restored := move (factors initial)
    let selected := FV.Reconstruction2D.supplied movedMesh movedTopology movedSeam restored.get
    unless inside movedMesh movedTopology movedSeam selected (move initial) ==
        Vector.ofFn (fun j => f[faceInv j]) &&
        stages movedStep (move initial) ==
          (stages (modeStep mesh topology seam mode) initial).map move do
      throw (IO.userError s!"periodic Burgers replay changed under relabeling at shear {shear}")

private def checkRates {n : Nat} (h : 2 ≤ n) (shear : Rat) (mode : Mesh2D.PeriodicMUSCL.Mode)
    (u expected : Values Rat (n * n)) (expectedSpeed expectedCfl : Rat) : IO Unit := do
  let mesh := (Mesh2D.Periodic.generate h (fun k => (k : Rat)) shear).mesh
  let seam := Mesh2D.Periodic.generateSeam h (fun k => (k : Rat)) shear
  let q := 1 / (n : Rat)
  let topology := FV.Periodic2D.generatedTopology n (fun k => (k : Rat)) shear
  let indexed := FV.Indexed2D.mesh mesh topology
  let indices := FV.Indexed2D.cellIndex mesh topology
  let reconstruction := FV.Reconstruction2D.reconstruct mesh topology seam mode 1
  let traces := FV.Periodic2D.stageTraces mesh topology seam FV.Periodic2D.burgersModel reconstruction u
  let pair := FV.facePair (m := indexed) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) () traces
  let coefficient (face : indexed.Face) :=
    let (left, right) := pair face
    dissipation (indexed.area face) left right
  let rates := FV.cellRates (m := indexed) indices 2 coefficient
  let actualSpeed := q * (FV.maximumCellRate rates).1
  unless rates.toArray == expected.toArray && actualSpeed == expectedSpeed &&
      dt * actualSpeed / q == expectedCfl do
    throw (IO.userError s!"periodic Burgers speed control failed at N={n}, shear={shear}")

#eval checkRates sizeTwo 0 .first constant (#v[12, 12, 12, 12]) 6 (3/8)
#eval checkRates sizeTwo (1/2) .first constant (#v[9, 9, 9, 9]) (9/2) (9/32)
#eval checkRates sizeTwo (3/2) .first constant (#v[9, 9, 9, 9]) (9/2) (9/32)
#eval checkRates sizeTwo (1/2) .first initial (#v[6, 10, 8, 12]) 6 (3/8)
#eval checkRates (n := 3) (by decide) (1/2) .musclBJ #v[-4, 2, 3, -4, -1, 3, 3, 0, -2]
  #v[18, 12, 57/4, 18, 9, 57/4, 33/2, 39/4, 51/4] 6 (9/16)

#eval checkSeams
#eval checkGrid 0
#eval checkGrid (1/2)
#eval checkGrid 1
#eval checkGrid (3/2)
#eval checkFreshFactors
#eval checkRelabel 0
#eval checkRelabel (1/2)
#eval checkRelabel 1
#eval checkRelabel (3/2)
#eval checkMode .first #[-7/4, 7/8, -1/2, 19/8] (977/2048) (294434837/536870912)
#eval checkMode .musclNone #[-51/32, 5/16, -43/64, 189/64] (49635/262144) (693146373595/3298534883328)
#eval checkMode .musclBJ #[-139/80, 7/8, -77/160, 75/32] (300379/655360)
  (9371940566110156751/17549579968839680000)

end ReviewCases.PeriodicBurgers
