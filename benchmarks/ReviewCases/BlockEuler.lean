import CaseFile.Indexed
import CFDLean.Exec.FV.Contracts.Blocks.Instances.Geometry
import CFDLean.Exec.FV.Fixed2DCompatibility
import CFDLean.Exec.FV.CellRates
import Init.Data.Nat.Sqrt.Basic

namespace CFDLean.ReviewCases.BlockEuler

open CFDLean.Exec CFDLean.Exec.FV
open Mesh2D.Euler (State state)

-- This statement checks the driver's actual owner selector, independently of Float arithmetic.
example {n ni nb : ℕ} {S : Type} (records : Mesh2D.Mesh Float n ni nb) (u : Mesh2D.Values S n) :
    CaseFile.Indexed.copyOwner records u = Contracts.Blocks.indexedOwnerMeans records u.get := by
  apply Vector.ext
  intro i hi
  simp only [CaseFile.Indexed.copyOwner, Contracts.Blocks.indexedOwnerMeans, Vector.getElem_map, Vector.getElem_ofFn]
  rfl

private local instance : Scalar Rat where
  abs x := max x (-x)
  max := max
  two := 2
  half := 1 / 2
  third := 1 / 3
  twoThirds := 2 / 3
  quarter := 1 / 4
  threeQuarters := 3 / 4

private def topology : Indexed2D.Topology Rat 2 1 2 where
  Node := Empty
  Edge := Empty
  nodePosition := Empty.elim
  cellNodes := fun _ => #[]
  faceEdges := fun _ => #[]

private def rationalSqrt (x : Rat) : Rat := (Nat.sqrt x.num.toNat : Rat) / (Nat.sqrt x.den : Rat)

private def splitProbe : Option (Array (Array Rat) × Array Rat × Array Rat × Array Bool × Array Bool) := do
  let records ← Mesh2D.decode? (α := Rat) (0 < ·) #[1, 1] #[(0, 1, 1, 0)] #[(0, -1, 0), (1, 1, 0)]
  let m := Indexed2D.mesh records topology
  let cells := Indexed2D.cellIndex records topology
  let dt : Rat := 3 / 8
  let u : Mesh2D.Values (State Rat) 2 := #v[state 1 0 0 2, state 4 0 0 2]
  let ext := records.boundary.map fun b => u[b.1]
  let model := Fixed2D.eulerModel (2 : Rat) Scalar.abs rationalSqrt max (fun _ => True) (fun _ => true)
  let transfer := Fixed2D.eulerTransfer (2 : Rat) Scalar.abs rationalSqrt max (fun _ => True) (fun _ => true)
  let coords := conservedComponents Rat 4
  let traces := Fixed2D.firstTraces records topology model coords u
  let e := fun (_ : Unit) (_ : m.Face) (tag : m.BoundaryTag) (_ : State Rat) => ext[tag]
  let speed (f : m.Face) :=
    let (left, right) := facePair e () traces f
    model.speed (m.area f) left right
  let next := (Fixed2D.firstOrderStep records topology model coords transfer 1 dt u ext).1
  let split := cellRateSums cells (fun f => speed f / 2)
  let bar := cellRateSums cells speed
  let splitFactors := m.cells.map fun c => dt * split.get (cells.slot c) / m.measure c
  let barFactors := m.cells.map fun c => dt * bar.get (cells.slot c) / m.measure c
  return (next.toArray.map (Array.ofFn ·), splitFactors, barFactors,
    splitFactors.map (fun x => decide (x ≤ 1)), barFactors.map (fun x => decide (x ≤ 1)))

-- Control (e). The sound-speed radicands are 4 and 1, and each area-norm radicand is 1.
#guard rationalSqrt 4 == 2 && rationalSqrt 1 == 1
#guard splitProbe == some (#[#[17/8, 0, 0, 2], #[23/8, 0, 0, 2]], #[3/4, 9/16], #[3/2, 9/8],
  #[true, true], #[false, false])

end CFDLean.ReviewCases.BlockEuler
