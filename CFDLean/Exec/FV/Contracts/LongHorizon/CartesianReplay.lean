import CFDLean.Exec.FV.Contracts.LongHorizon.ArithmeticStep
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianRecord

/-! Segmented replay for the two existing square Cartesian state representations. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open Lean Multidimensional CFDLean.Exec.E1.Interval
open Mesh2D (Values)
open scoped CFDLean.Exec.E1.Interval

variable {p n : Nat}

def cartesianBurgersInitial (size : Nat) (data : Json) : Except String (Values (Eval p) size) := do
  let native ← NativeReplay.nativeRow 1 data
  let values ← native.mapM NativeReplay.floatValue
  NativeReplay.fitSize size (values.map (constant p))

def cartesianEulerInitial (size : Nat) (data : Json) :
    Except String (Values (CartesianEuler.State (Eval p)) size) := do
  let cells ← data.getArr?
  let points ← cells.mapM fun row => do
    let native ← NativeReplay.nativeRow 4 (.arr #[row])
    let values ← native.mapM NativeReplay.floatValue
    NativeReplay.fitSize 4 (values.map (constant p))
  NativeReplay.fitSize size points

private def inputSlots : Values (Fin 6) 3 := #v[0, 1, 3]

private def checkCfls (dt : Eval p) (index : Nat) (rate : Values (Eval p) (n * n)) :
    Except ArithmeticRefusal ℚ := do
  let results ← rate.toArray.mapM fun r => do
    requireUpper (← fromEval (dt * r)) (1/2) "cfl" index
  return results.max?.getD 0

private def burgersTags (method : CartesianBurgers.Reconstruction) (u : Values (Eval p) (n * n)) : Json :=
  match method with
  | .firstOrder => .null
  | .weno => toJson "all-weno-points-used"
  | .vanLeer => toJson (Array.ofFn fun f : Fin (2 * (n * n)) =>
    let (_, cell) := (PeriodicMesh2D.faceIndex n).symm f
    let owner := PeriodicMesh2D.cellIndex n cell
    let (before, after) := Reconstruction2D.directionalNeighbors owner f
    CFDLean.Exec.ScalarSign.isPos ((u[owner] - u[before]) * (u[after] - u[owner])))

def checkBurgersCartesian (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon : ℚ)
    (previous : Values (Eval p) (n * n)) (obs : ObservedStep) :
    Except ArithmeticRefusal (ArithmeticStep (Values (Eval p) (n * n))) := do
  let dt ← (decode obs.timestep).mapError ArithmeticRefusal.interval
  unless 0 < dt do throw ⟨.invalid, "invalid-parameters", none⟩
  let e := constant p epsilon
  let t := constant p dt
  let stages ← (intervalBurgersStages p h method e t previous).mapError ArithmeticRefusal.inherited
  let cfl ← (List.finRange 3).mapM fun visit => do
    let index := inputSlots[visit]
    let stage := stages[index]
    unless burgersTags method stage == obs.branches[visit] do
      throw ⟨.numerical, "native-branch-mismatch", some index.val⟩
    checkCfls t index.val (intervalBurgersRates p h method e stage)
  let slots ← (List.finRange 6).mapM fun i => do
    let bounds ← checkedFrame (squareCellVolume n) i.val obs.slots[i] stages[i].toArray
    return ({ bounds } : ArithmeticSlot)
  return ⟨dt, stages[5], slots.toArray, cfl.foldl max 0, none, none⟩

private def eulerMargins (gamma : Eval p) (index : Nat) (state : CartesianEuler.State (Eval p)) :
    Except ArithmeticRefusal (ℚ × ℚ) := do
  let rho ← requireLower (← fromEval (state.get 0)) eulerMargin "density-margin" index
  let pressure ← requireLower (← fromEval (Mesh2D.Euler.pressure gamma state.get)) eulerMargin
    "pressure-margin" index
  return (rho, pressure)

def checkEulerCartesian (h : 2 ≤ n) (method : CartesianEuler.Method) (gamma epsilon : ℚ)
    (previous : Values (CartesianEuler.State (Eval p)) (n * n)) (obs : ObservedStep) :
    Except ArithmeticRefusal (ArithmeticStep (Values (CartesianEuler.State (Eval p)) (n * n))) := do
  let dt ← (decode obs.timestep).mapError ArithmeticRefusal.interval
  unless 0 < dt && 1 < gamma do throw ⟨.invalid, "invalid-parameters", none⟩
  let g := constant p gamma
  let e := constant p epsilon
  let t := constant p dt
  let stages ←
    (intervalEulerCartesianStages h method g e t previous (some obs.branches)).mapError ArithmeticRefusal.inherited
  let grid := intervalGrid p h
  let topology := intervalTopology p n
  let seam := intervalSeam p h
  let model := intervalEulerCartesianModel g
  let quadrature := intervalRule p
  let cfl ← (List.finRange 3).mapM fun visit => do
    let index := inputSlots[visit]
    let stage := stages[index]
    let expected := obs.branches[visit]
    unless eulerCartesianBranches grid topology seam method model e quadrature stage == expected do
      throw ⟨.numerical, "native-branch-mismatch", some index.val⟩
    let points ← (intervalEulerCartesianPoints grid topology seam method g e quadrature stage
      (some expected)).mapError ArithmeticRefusal.inherited
    checkCfls t index.val (eulerCartesianRates grid topology method model points)
  let slots ← (List.finRange 6).mapM fun i => do
    let stage := stages[i]
    let margins ← stage.toArray.mapM (eulerMargins g i.val)
    let bounds ← checkedFrame (squareCellVolume n) i.val obs.slots[i] (packEulerCartesian stage)
    return (⟨bounds, (margins.map Prod.fst).min?, (margins.map Prod.snd).min?⟩ : ArithmeticSlot)
  return ⟨dt, stages[5], slots.toArray, cfl.foldl max 0, none, none⟩

end CFDLean.Exec.FV.Contracts.LongHorizon
