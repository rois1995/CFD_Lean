import Lean.Elab.Command
import Lean.Data.Json
import Lean.Util.CollectAxioms
import CFDLean.Exec.FV.Periodic2DCompatibility
import CFDLean.Exec.FV.Periodic2DAdvectionRate

/-! Compile this file against the pinned checkout before the CFL reference retirement. -/

open Lean Elab Command

namespace CFDLean.Verification.ContractsC3PeriodicRateArchive

open Exec Exec.FV Exec.FV.Periodic2D
open Exec.Mesh2D (Area Values)
open Exec.Mesh2D.PeriodicMUSCL (Grid Mode)
open Exec.FV.Reconstruction2D (reconstruct)

variable {α : Type} [Scalar α] {N : Nat}

theorem sharedRatePremises [LT α] [DecidableLT α]
    (grid : Grid α N) (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (seam : Mesh2D.Periodic.SeamData α N) (mode : Mode) (one q : α)
    (u : Values α (N * N)) :
    let m := Indexed2D.mesh grid topology
    let index := Indexed2D.cellIndex grid topology
    let traces := stageTraces grid topology seam burgersModel
      (reconstruct grid topology seam mode one) u
    let pair := facePair (m := m) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) () traces
    let coefficient : m.Face → α := fun f =>
      let (left, right) := pair f
      Mesh2D.PeriodicBurgers.dissipation (m.area f) left right
    let rates := cellRates (m := m) index Scalar.two coefficient
    let saved := Mesh2D.PeriodicBurgers.stageDissipations mode one grid seam u
    let oldRates := Mesh2D.PeriodicBurgers.localRates grid (Vector.ofFn fun f => saved[f].2.2)
    (∀ f : Fin (2 * (N * N)),
      pair (.inl f) = (Mesh2D.PeriodicMUSCL.traces mode one grid seam u)[f] ∧
      coefficient (.inl f) = saved[f].2.2) ∧
    rates.toArray = oldRates.toArray ∧
    (∀ i : Fin m.cells.size, ∃ j : Fin (N * N),
      i.val = j.val ∧ m.cells[i] = j ∧
      m.measure m.cells[i] = grid.volume[j] ∧ rates[i] = oldRates[j]) ∧
    Mesh2D.PeriodicBurgers.speed q oldRates =
      (q * (maximumCellRate rates).1, (maximumCellRate rates).2) := by
  intro m index traces pair coefficient rates saved oldRates
  have traceAt (f : Fin (2 * (N * N))) :
      pair (.inl f) = (Mesh2D.PeriodicMUSCL.traces mode one grid seam u)[f] :=
    Reconstruction2D.traces_eqGeneric grid topology seam mode one burgersModel rfl rfl u f
  have coefficientAt (f : Fin (2 * (N * N))) : coefficient (.inl f) = saved[f].2.2 := by
    change Mesh2D.PeriodicBurgers.dissipation grid.interior[f].area
      (pair (.inl f)).1 (pair (.inl f)).2 = _
    rw [traceAt]
    simp only [saved, Mesh2D.PeriodicBurgers.stageDissipations, Fin.getElem_fin, Vector.getElem_ofFn]
  let columns : Values α (2 * (N * N)) := Vector.ofFn fun f => saved[f].2.2
  have coefficientEq :
      coefficient = Indexed2D.faceValues (fun f => columns[f]) Fin.elim0 := by
    funext face
    cases face with
    | inr tag => exact Fin.elim0 tag
    | inl f =>
      change coefficient (.inl f) = columns[f]
      rw [coefficientAt]
      simp only [columns, Fin.getElem_fin, Vector.getElem_ofFn]
  have ratesEq : rates.toArray = oldRates.toArray := by
    change (cellRates (m := m) index Scalar.two coefficient).toArray =
      (Mesh2D.PeriodicBurgers.localRates grid columns).toArray
    rw [coefficientEq]
    exact Mesh2D.PeriodicBurgers.localRates_eqGeneric grid topology columns
  refine ⟨fun f => ⟨traceAt f, coefficientAt f⟩, ratesEq, ?_, ?_⟩
  · intro i
    let j : Fin (N * N) := ⟨i.val, by simpa [m] using i.isLt⟩
    have same : m.cells[i] = j := by simp [m, j]
    refine ⟨j, rfl, same, ?_, ?_⟩
    · rw [same]
      rfl
    · change rates.toArray[i.val]'(by rw [Vector.size_toArray]; exact i.isLt) =
        oldRates.toArray[i.val]'(by rw [Vector.size_toArray]; exact j.isLt)
      exact getElem_congr_coll ratesEq
  · have sizeEq : m.cells.size = N * N := by simp [m]
    have sameRates : rates.cast sizeEq = oldRates := Vector.toArray_inj.mp ratesEq
    have castMax {k l : Nat} (h : k = l) (v : _root_.Vector α k) :
        maximumCellRate (v.cast h) = maximumCellRate v := by
      cases h
      rfl
    rw [Mesh2D.PeriodicBurgers.speed_eqGeneric, ← sameRates, castMax]

end CFDLean.Verification.ContractsC3PeriodicRateArchive

private def archivedClaims : List Name :=
  [`CFDLean.Exec.FV.Reconstruction2D.stageDissipations_eqGeneric,
   `CFDLean.Exec.FV.Periodic2D.burgersRadius_eq_legacy,
   `CFDLean.Exec.Mesh2D.PeriodicBurgers.localRates_eqGeneric,
   `CFDLean.Exec.Mesh2D.PeriodicBurgers.speed_eqGeneric,
   `CFDLean.Exec.Mesh2D.PeriodicBurgers.faceRate_eqStageDissipations]

run_cmd do
  let env ← getEnv
  for name in archivedClaims ++ [`CFDLean.Verification.ContractsC3PeriodicRateArchive.sharedRatePremises] do
    let some (.thmInfo info) := env.find? name
      | throwError "Missing archived periodic rate theorem {name}"
    let raw ← liftTermElabM <| withOptions (fun opts =>
      (opts.setBool `pp.notation false).setBool `pp.coercions false) do
        return toString (← PrettyPrinter.ppExpr info.type)
    let axioms ← collectAxioms name
    let record := Json.mkObj [("name", toJson name.toString), ("raw_type", toJson raw),
      ("axioms", toJson (axioms.toList.mergeSort Name.lt |>.map Name.toString))]
    logInfo ("C3_PERIODIC_RATE " ++ record.compress)
