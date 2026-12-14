import CFDLean.Exec.FV.Contracts.Blocks.Instances.Euler2D
import CFDLean.Exec.FV.Contracts.Blocks.Instances.Geometry
import CFDLean.Exec.FV.Contracts.Blocks.Tableau

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open Mesh2D (Values)
open Mesh2D.Euler (State)

variable {n ni nb : ℕ} (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)

local notation "mesh" => Indexed2D.mesh records topology
local notation "cells" => Indexed2D.cellIndex records topology
local notation "incidences" => Indexed2D.incidenceIndex records topology
local notation "coords" => conservedComponents ℝ 4
local notation "stencil" => (fun c : Fin n => #[c])

variable (γ : ℝ) (test : State ℝ → Bool)

local notation "model" => euler2DModel γ test
local notation "transfer" => euler2DTransfer γ test
local notation "splitRate" => euler2DSplitRate γ test
local notation "domain" => euler2DDomain γ

abbrev indexedEulerCFL (exterior : ExteriorTrace ℝ mesh (State ℝ)) (time dt : ℝ)
    (u : Fin n → State ℝ) : Prop :=
  FirstOrderCFL model coords stencil cells incidences exterior splitRate time dt u

def indexedEulerStageSafety (exterior : ExteriorTrace ℝ mesh (State ℝ)) (tab : ShuOsherTableau ℝ)
    (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (u : Fin n → State ℝ) : Prop :=
  FirstOrderStageSafety model coords stencil cells incidences transfer exterior splitRate tab stageTime time dt u

def indexedEulerRun (exterior : ExteriorTrace ℝ mesh (State ℝ)) (tab : ShuOsherTableau ℝ)
    (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (u : Fin n → State ℝ) : Fin n → State ℝ :=
  firstOrderRun model coords stencil cells incidences transfer exterior tab stageTime time dt u

private theorem indexedEuler_roundTrip (u : Fin n → State ℝ) (c : Fin n) :
    SelectedRoundTripAt (m := mesh) model coords stencil u c := rfl

theorem indexedEuler_firstOrderStep_eq (time dt : ℝ) (u : Values (State ℝ) n)
    (ext : Values (State ℝ) nb) :
    firstOrderStep model coords stencil cells incidences transfer (fixedExterior ext.get) time dt u.get =
      (Fixed2D.firstOrderStep records topology model coords transfer 1 dt u ext).1.get := by
  let traces := lift (m := mesh) model coords firstOrder stencil cells incidences u.get
  let faces := Fixed2D.faceArrays records topology transfer traces ext
  have pair (f : Indexed2D.Face ni nb) :
      Indexed2D.faceValues faces.1.get faces.2.get f =
      transfers (m := mesh) transfer (fixedExterior ext.get) time traces f := by
    cases f <;> simp [faces, Fixed2D.faceArrays, Indexed2D.faceValues, Vector.get] <;> rfl
  funext c
  change u.get c - (model).scale (dt / (mesh).measure c)
    (scatter model cells (transfers (m := mesh) transfer (fixedExterior ext.get) time traces) c) =
    (Fixed2D.advanceFromTransfers records topology model 1 dt u faces.1 faces.2).get c
  rw [← funext pair]
  let step (c : Fin n) := u.get c - (model).scale (dt / (mesh).measure c)
    (scatter model cells (Indexed2D.faceValues faces.1.get faces.2.get) c)
  change step c = (Vector.ofFn step)[c]
  exact (Vector.getElem_ofFn (f := step) c.isLt).symm

theorem indexedEuler_fixed_mem (hg : 1 < γ) (positive : ∀ c : Fin n, 0 < records.volume[c])
    (closed : IndexedClosure records) (time dt : ℝ) (u : Values (State ℝ) n) (ext : Values (State ℝ) nb)
    (initial : ∀ c, u.get c ∈ domain) (exterior : ∀ b, ext.get b ∈ domain) (nonneg : 0 ≤ dt)
    (cfl : indexedEulerCFL records topology γ test (fixedExterior ext.get) time dt u.get) :
    ∀ c, (Fixed2D.firstOrderStep records topology model coords transfer 1 dt u ext).1.get c ∈ domain := by
  rw [← indexedEuler_firstOrderStep_eq records topology γ test time dt u ext]
  exact firstOrder_mem (m := mesh) model coords stencil cells incidences transfer (fixedExterior ext.get)
    (euler2D_modelContract γ hg test) (euler2D_fluxContract γ hg test)
    (indexed_meshContract records topology positive closed)
    (fixedExterior_contract (m := mesh) (T := ℝ) (K := domain) ext.get exterior)
    time dt u.get nonneg initial (indexedEuler_roundTrip records topology γ test u.get) cfl

theorem indexedEuler_owner_mem (hg : 1 < γ) (positive : ∀ c : Fin n, 0 < records.volume[c])
    (closed : IndexedClosure records) (time dt : ℝ) (u : Values (State ℝ) n)
    (initial : ∀ c, u.get c ∈ domain) (nonneg : 0 ≤ dt)
    (cfl : indexedEulerCFL records topology γ test ownerExterior time dt u.get) :
    ∀ c, (Fixed2D.firstOrderStep records topology model coords transfer 1 dt u
      (indexedOwnerMeans records u.get)).1.get c ∈ domain := by
  refine indexedEuler_fixed_mem records topology γ test hg positive closed time dt u
    (indexedOwnerMeans records u.get) initial ?_ nonneg ?_
  · intro tag
    simpa only [indexedOwnerMeans_get] using initial records.boundary[tag].1
  · unfold indexedEulerCFL FirstOrderCFL at *
    simpa only [← indexed_ownerPair_eq records topology model coords stencil time u.get
      (indexedEuler_roundTrip records topology γ test u.get)] using cfl

theorem indexedEuler_step_mem (hg : 1 < γ) (positive : ∀ c : Fin n, 0 < records.volume[c])
    (closed : IndexedClosure records) (time dt : ℝ) (u : Values (State ℝ) n) (ext : Values (State ℝ) nb)
    (initial : ∀ c, u.get c ∈ domain) (exterior : ∀ b, ext.get b ∈ domain) (nonneg : 0 ≤ dt)
    (cfl : indexedEulerCFL records topology γ test (fixedExterior ext.get) time dt u.get) :
    ∀ c, (Mesh2D.step records (model).scale transfer dt u ext).get c ∈ domain := by
  have executable := indexedEuler_fixed_mem records topology γ test hg positive closed
    time dt u ext initial exterior nonneg cfl
  rw [Fixed2D.step_eqGeneric records topology model rfl rfl rfl coords transfer 1 dt u ext rfl
    (fun _ => rfl)] at executable
  exact executable

private theorem indexedEuler_run_mem (hg : 1 < γ) (positive : ∀ c : Fin n, 0 < records.volume[c])
    (closed : IndexedClosure records) (exterior : ExteriorTrace ℝ mesh (State ℝ))
    (boundary : BoundaryContract (m := mesh) (T := ℝ) exterior domain)
    (tab : ShuOsherTableau ℝ) (contract : TimeContract tab)
    (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (u : Fin n → State ℝ) (initial : ∀ c, u c ∈ domain)
    (guards : indexedEulerStageSafety records topology γ test exterior tab stageTime time dt u) :
    ∀ c, indexedEulerRun records topology γ test exterior tab stageTime time dt u c ∈ domain := by
  unfold indexedEulerStageSafety at guards
  unfold indexedEulerRun
  exact firstOrderRun_mem (S := State ℝ) (m := mesh) (K := domain) (rate := splitRate) (central := 1/2)
    model coords stencil cells incidences transfer exterior
    (euler2D_modelContract γ hg test) (euler2D_fluxContract γ hg test)
    (indexed_meshContract records topology positive closed) boundary tab contract
    stageTime time dt u initial guards

theorem indexedEuler_ssprk2_mem (hg : 1 < γ) (positive : ∀ c : Fin n, 0 < records.volume[c])
    (closed : IndexedClosure records) (exterior : ExteriorTrace ℝ mesh (State ℝ))
    (boundary : BoundaryContract (m := mesh) (T := ℝ) exterior domain)
    (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (u : Fin n → State ℝ)
    (initial : ∀ c, u c ∈ domain)
    (guards : indexedEulerStageSafety records topology γ test exterior (ssprk2Tableau 1) stageTime time dt u) :
    ∀ c, indexedEulerRun records topology γ test exterior (ssprk2Tableau 1) stageTime time dt u c ∈ domain :=
  indexedEuler_run_mem records topology γ test hg positive closed exterior boundary _ ssprk2_timeContract
    stageTime time dt u initial guards

theorem indexedEuler_ssprk3_mem (hg : 1 < γ) (positive : ∀ c : Fin n, 0 < records.volume[c])
    (closed : IndexedClosure records) (exterior : ExteriorTrace ℝ mesh (State ℝ))
    (boundary : BoundaryContract (m := mesh) (T := ℝ) exterior domain)
    (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (u : Fin n → State ℝ)
    (initial : ∀ c, u c ∈ domain)
    (guards : indexedEulerStageSafety records topology γ test exterior (ssprk3Tableau 1) stageTime time dt u) :
    ∀ c, indexedEulerRun records topology γ test exterior (ssprk3Tableau 1) stageTime time dt u c ∈ domain :=
  indexedEuler_run_mem records topology γ test hg positive closed exterior boundary _ ssprk3_timeContract
    stageTime time dt u initial guards

end CFDLean.Exec.FV.Contracts.Blocks
