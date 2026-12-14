import CFDLean.Exec.FV.Fixed2DCompatibility
import CFDLean.Exec.FV.Contracts.Blocks.Instances.IndexedScatter
import CFDLean.Exec.FV.Contracts.Blocks.Instances.PeriodicLine
import CFDLean.Exec.FV.Contracts.Periodic2DBalance

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open Mesh2D (Values)
open scoped BigOperators

theorem periodic1D_meshContract {n : ℕ} (width : Fin n → ℝ) (area : ℝ)
    (positive : ∀ c, 0 < width c) : MeshContract (Periodic1D.mesh width area) := by
  refine ⟨positive, fun c => ?_⟩
  simpa only [sub_self] using periodic_signed_sum width area (fun _ => area) c

private def areaVectorAdd : Mesh2D.Area ℝ →+ CFDLean.Vector 2 where
  toFun := Mesh2D.areaVector
  map_zero' := by
    funext j
    fin_cases j <;> rfl
  map_add' a b := by
    funext j
    fin_cases j <;> rfl

private theorem areaVector_eq_zero {a : Mesh2D.Area ℝ} (h : areaVectorAdd a = 0) : a = 0 :=
  Prod.ext (congrFun h 0) (congrFun h 1)

private theorem areaVector_ite (p : Prop) [Decidable p] (x : Mesh2D.Area ℝ) :
    areaVectorAdd (if p then x else 0) = if p then Mesh2D.areaVector x else 0 := by
  by_cases h : p <;> simp [h]
  rfl

variable {n ni nb : ℕ}

def IndexedClosure (records : Mesh2D.Mesh ℝ n ni nb) : Prop :=
  let geometry := Mesh2D.geometry records
  ∀ c, FixedMesh.residual geometry.interfaces geometry.interiorArea geometry.boundaryArea c = 0

theorem indexed_meshContract (records : Mesh2D.Mesh ℝ n ni nb)
    (topology : Indexed2D.Topology ℝ n ni nb) (positive : ∀ c : Fin n, 0 < records.volume[c])
    (closed : IndexedClosure records) : MeshContract (Indexed2D.mesh records topology) := by
  classical
  refine ⟨positive, fun c => ?_⟩
  let inside := records.interior.map fun f => f.area
  let outside := records.boundary.map Prod.snd
  have oriented (k : Contribution (Indexed2D.mesh records topology)) :
      (Indexed2D.mesh records topology).area k.face =
        Indexed2D.faceValues inside.get outside.get k.face := by
    cases k.face <;> simp [Indexed2D.faceValues, inside, outside, Vector.get]
  calc
    _ = (Mesh2D.scatter records inside outside)[c] := by
      rw [indexed_scatter_agrees records topology inside outside c]
      exact Finset.sum_congr rfl fun k _ => congrArg k.orient (oriented k)
    _ = 0 := ?_
  rw [Mesh2D.scatter_refines]
  apply areaVector_eq_zero
  let geometry := Mesh2D.geometry records
  have convertResidual : areaVectorAdd (FixedMesh.residual geometry.interfaces
      (fun j => inside[j]) (fun j => outside[j]) c) =
      FixedMesh.residual geometry.interfaces geometry.interiorArea geometry.boundaryArea c := by
    unfold FixedMesh.residual
    rw [map_add, map_sum, map_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro f _
      unfold FixedMesh.interior
      rw [map_sub]
      have hf : inside[f] = records.interior[f].area := Vector.getElem_map _ _
      dsimp only
      rw [hf]
      exact congrArg₂ (· - ·) (areaVector_ite _ _) (areaVector_ite _ _)
    · apply Finset.sum_congr rfl
      intro b _
      have hb : outside[b] = records.boundary[b].2 := Vector.getElem_map _ _
      dsimp only
      rw [hb]
      exact areaVector_ite _ _
  exact convertResidual.trans (closed c)

theorem generatedPeriodic2D_meshContract {N : ℕ} (h : 2 ≤ N) (shear : ℝ) :
    MeshContract (Indexed2D.mesh (Mesh2D.PeriodicMUSCL.realMesh h shear)
      (Periodic2D.generatedTopology N (fun i => (i : ℝ)) shear)) :=
  indexed_meshContract _ _ (generated_volume_positive h shear) (generated_metric_closed h shear)

section Boundary

variable {T S : Type} {m : Mesh ℝ}

def fixedExterior (ext : m.BoundaryTag → S) : ExteriorTrace T m S :=
  fun _ _ tag _ => ext tag

def ownerExterior : ExteriorTrace T m S := fun _ _ _ owner => owner

theorem fixedExterior_contract {K : Set S} (ext : m.BoundaryTag → S) (admissible : ∀ tag, ext tag ∈ K) :
    BoundaryContract (T := T) (fixedExterior (m := m) ext) K :=
  ⟨fun _ _ tag {_} _ => admissible tag⟩

theorem ownerExterior_contract (K : Set S) :
    BoundaryContract (T := T) (ownerExterior (m := m)) K :=
  ⟨fun _ _ _ {_} h => h⟩

end Boundary

def indexedOwnerMeans {α S : Type} (records : Mesh2D.Mesh α n ni nb) (u : Fin n → S) :
    Values S nb :=
  Vector.ofFn fun tag => u records.boundary[tag].1

@[simp] theorem indexedOwnerMeans_get {α S : Type} (records : Mesh2D.Mesh α n ni nb)
    (u : Fin n → S) (tag : Fin nb) :
    (indexedOwnerMeans records u).get tag = u records.boundary[tag].1 :=
  Vector.getElem_ofFn (f := fun b : Fin nb => u records.boundary[b].1) tag.isLt

theorem indexed_ownerPair_eq {S : Type} [AddCommGroup S] [Module ℝ S]
    (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)
    (model : Model ℝ (Mesh2D.Area ℝ) S) (components : Components ℝ S) (stencil : Fin n → Array (Fin n))
    (time : ℝ) (u : Fin n → S) (roundTrip : ∀ c,
      SelectedRoundTripAt (m := Indexed2D.mesh records topology) model components stencil u c)
    (f : Indexed2D.Face ni nb) :
    firstOrderPair model components stencil (Indexed2D.cellIndex records topology)
      (Indexed2D.incidenceIndex records topology) ownerExterior time u f =
    firstOrderPair model components stencil (Indexed2D.cellIndex records topology)
      (Indexed2D.incidenceIndex records topology) (fixedExterior (indexedOwnerMeans records u).get) time u f := by
  cases f with
  | inl f => rfl
  | inr tag =>
    let trace := lift model components firstOrder stencil (Indexed2D.cellIndex records topology)
      (Indexed2D.incidenceIndex records topology) u (.inr tag)
    change (trace, trace) = (trace, (indexedOwnerMeans records u).get tag)
    have h : trace = u records.boundary[tag].1 :=
      lift_firstOrder_at _ _ _ _ _ _ _ (roundTrip _)
    rw [h, indexedOwnerMeans_get]

section FirstOrderStep

variable {State : Type} (records : Mesh2D.Mesh ℝ n ni nb)
variable (topology : Indexed2D.Topology ℝ n ni nb)
variable (model : Model ℝ (Mesh2D.Area ℝ) State) (coords : Components ℝ State)
variable (flux : NumericalTransfer (Mesh2D.Area ℝ) State)
local notation "mesh" => Indexed2D.mesh records topology
local notation "cells" => Indexed2D.cellIndex records topology
local notation "incidences" => Indexed2D.incidenceIndex records topology
local notation "stencil" => (fun c : Fin n => #[c])

/-- The shared indexed driver's stored face transfers give the contracted FE step. -/
theorem indexed_firstOrderStep_eq (time dt : ℝ) (u : Mesh2D.Values State n)
    (ext : Mesh2D.Values State nb) :
    firstOrderStep model coords stencil cells incidences flux (fixedExterior ext.get) time dt u.get =
      (Fixed2D.firstOrderStep records topology model coords flux 1 dt u ext).1.get := by
  let traces := lift (m := mesh) model coords firstOrder stencil cells incidences u.get
  let faces := Fixed2D.faceArrays records topology flux traces ext
  have pair (f : Indexed2D.Face ni nb) :
      Indexed2D.faceValues faces.1.get faces.2.get f =
      transfers (m := mesh) flux (fixedExterior ext.get) time traces f := by
    cases f <;> simp [faces, Fixed2D.faceArrays, Indexed2D.faceValues, Vector.get] <;> rfl
  funext c
  change model.sub (u.get c) (model.scale (dt / (mesh).measure c)
    (scatter model cells (transfers (m := mesh) flux (fixedExterior ext.get) time traces) c)) =
    (Fixed2D.advanceFromTransfers records topology model 1 dt u faces.1 faces.2).get c
  rw [← funext pair]
  let step (c : Fin n) := model.sub (u.get c) (model.scale (dt / (mesh).measure c)
    (scatter model cells (Indexed2D.faceValues faces.1.get faces.2.get) c))
  change step c = (Vector.ofFn step)[c]
  exact (Vector.getElem_ofFn (f := step) c.isLt).symm

end FirstOrderStep

end CFDLean.Exec.FV.Contracts.Blocks
