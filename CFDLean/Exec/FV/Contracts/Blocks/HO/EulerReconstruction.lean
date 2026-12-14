import CFDLean.Exec.FV.Contracts.Blocks.HO.EulerStages
import CFDLean.Exec.FV.Contracts.Blocks.HO.CartesianMUSCL

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open CFDLean.PeriodicMesh2D (cellIndex faceIndex neighbor)
open Mesh2D (Values)
open scoped BigOperators

variable {n : ℕ}

def eulerLineMusclStage (dx : ℝ) (limiter : Limiter) (u : Fin n → Vector 3) :=
  let raw := rawLineTraces dx (conservedComponents ℝ 3) (Periodic1D.muscl (limiterSlope limiter)) u
  periodicChainStage (fun _ => dx) .endpoints raw (fun c j => raw (c, j.val == 1))

/-- Uniform Euler MUSCL supplies the mean identity and uses every checked raw conserved trace. -/
theorem eulerLine_muscl_contract (γ dx : ℝ) (positive : 0 < dx) (limiter : Limiter)
    (u : Fin n → Vector 3) (time : ℝ)
    (members : ∀ c side, rawLineTraces dx (conservedComponents ℝ 3)
      (Periodic1D.muscl (limiterSlope limiter)) u (c, side) ∈ eulerLineDomain γ) :
    let stage := eulerLineMusclStage dx limiter u
    ReconstructionContract stage.samples stage.traces (periodicChainExterior _) (eulerLineDomain γ) time u ∧
      SubcellPartitionContract stage.partition := by
  dsimp only [eulerLineMusclStage]
  constructor
  · apply periodicChain_reconstruction
    · intro cell
      funext k
      rw [Fin.sum_univ_two]
      let trace := Periodic1D.muscl (width := fun _ : Fin n => dx) (unitArea := 1)
        (limiterSlope limiter) (fun c => u c k) cell
      change (1/2 : ℝ) * trace (cell, false) + (1/2 : ℝ) * trace (cell, true) = u cell k
      have mean : (trace (cell, false) + trace (cell, true)) / 2 = u cell k :=
        uniform_muscl_mean dx positive limiter (fun c => u c k) cell
      linarith only [mean]
    · exact fun cell j => members cell (j.val == 1)
    · intro cell side
      cases side <;> rfl
  · exact periodicChain_partition _ _ _ _

def eulerLineWenoStage (dx epsilon : ℝ) (u : Fin n → Vector 3) :=
  let raw := rawLineTraces dx (conservedComponents ℝ 3) (Periodic1D.wenoJS5 epsilon) u
  periodicChainStage (fun _ => dx) .lobatto raw (lineLobattoPoint (conservedComponents ℝ 3) u raw)

/-- Uniform Euler WENO checks all raw traces and the conserved Lobatto midpoint. -/
theorem eulerLine_weno_contract (γ dx epsilon : ℝ) (u : Fin n → Vector 3) (time : ℝ)
    (members : ∀ c j, lineLobattoPoint (conservedComponents ℝ 3) u
      (rawLineTraces dx (conservedComponents ℝ 3) (Periodic1D.wenoJS5 epsilon) u) c j ∈ eulerLineDomain γ) :
    let stage := eulerLineWenoStage dx epsilon u
    ReconstructionContract stage.samples stage.traces (periodicChainExterior _) (eulerLineDomain γ) time u ∧
      SubcellPartitionContract stage.partition := by
  dsimp only [eulerLineWenoStage]
  constructor
  · apply periodicChain_reconstruction
    · exact eulerLine_lobatto_mean u _
    · exact members
    · intro cell side
      cases side <;> rfl
  · exact periodicChain_partition _ _ _ _

variable (h : 2 ≤ n)

abbrev EulerCartesianMusclMode := Limiter ⊕ Mesh2D.PeriodicMUSCL.Mode

def eulerCartesianMusclTrace (mode : EulerCartesianMusclMode) (u : Values (Mesh2D.Euler.State ℝ) (n * n)) :
    Fin (n * n) → Fin 2 → Bool → Mesh2D.Euler.State ℝ :=
  fun i d side k =>
    let component := u.map fun state => state k
    match mode with
    | .inl limiter => directionalCartesianTrace h limiter component.get i d side
    | .inr linear =>
      let cell := (cellIndex n).symm i
      if side then (cartesianLinearPairs h linear component (d, (neighbor d).symm cell)).2
      else (cartesianLinearPairs h linear component (d, cell)).1

private theorem eulerCartesianMusclTrace_mean (mode : EulerCartesianMusclMode)
    (u : Values (Mesh2D.Euler.State ℝ) (n * n)) (cell : Fin (n * n)) (d : Fin 2) (k : Fin 4) :
    let trace := eulerCartesianMusclTrace h mode u cell d
    (trace false k + trace true k) / 2 = u[cell] k := by
  let component : Values ℝ (n * n) := u.map fun state => state k
  let c := (cellIndex n).symm cell
  have data : component[cell] = u[cell] k := Vector.getElem_map _ _
  cases mode with
  | inl limiter =>
    rw [← data]
    simpa [eulerCartesianMusclTrace, directionalCartesianTrace, component, c, Vector.get] using
      directional_muscl_mean (Mesh2D.PeriodicMUSCL.realMesh h 0)
        (Periodic2D.generatedTopology n (fun i => (i : ℝ)) 0) limiter component.get d c
  | inr mode =>
    rw [← data]
    simpa [eulerCartesianMusclTrace, component, c] using cartesian_linear_pair_mean h mode component d c

/-- Both Cartesian limiter routes check conserved samples, with a quarter of the mass per trace. -/
theorem eulerCartesian_muscl_contract (γ : ℝ) (mode : EulerCartesianMusclMode)
    (u : Values (Mesh2D.Euler.State ℝ) (n * n)) (time : ℝ)
    (members : ∀ c d side, eulerCartesianMusclTrace h mode u c d side ∈ euler2DDomain γ) :
    let stage := cartesianMidpointStage h (eulerCartesianMusclTrace h mode u)
    ReconstructionContract stage.samples stage.traces (cartesianChainExterior h) (euler2DDomain γ) time u.get ∧
      SubcellPartitionContract stage.partition := by
  dsimp only [cartesianMidpointStage]
  constructor
  · apply cartesianChain_reconstruction
    · norm_num
    · exact fun _ => zero_lt_one
    · norm_num
    · intro cell
      let f : Fin 2 × Fin 1 ≃ Fin (2 * 1) := finProdFinEquiv
      let trace := eulerCartesianMusclTrace h mode u cell
      change ∑ l : Fin (2 * 1), ((1/2 : ℝ) • ∑ j : Fin 2,
        (1/2 : ℝ) • trace (finProdFinEquiv.symm l).1 (j.val == 0)) = _
      rw [← Equiv.sum_comp f, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [f, Equiv.symm_apply_apply, Fin.sum_univ_one, Fin.sum_univ_two]
      funext k
      change (1/2 : ℝ) * ((1/2 : ℝ) * trace 0 true k + (1/2 : ℝ) * trace 0 false k) +
        (1/2 : ℝ) * ((1/2 : ℝ) * trace 1 true k + (1/2 : ℝ) * trace 1 false k) = u[cell] k
      linarith only [eulerCartesianMusclTrace_mean h mode u cell 0 k,
        eulerCartesianMusclTrace_mean h mode u cell 1 k]
    · exact fun c l j => members c (finProdFinEquiv.symm l).1 (j.val == 0)
  · exact cartesianChain_partition h _ _ _ _ (fun _ => zero_lt_one)

/-- The Cartesian Euler WENO contract assumes strict membership of its actual raw samples. -/
theorem eulerCartesian_weno_contract (γ epsilon : ℝ)
    (u : Values (Mesh2D.Euler.State ℝ) (n * n)) (time : ℝ)
    (members : ∀ c l j, cartesianWenoPoint h (conservedComponents ℝ 4) epsilon u c l j ∈ euler2DDomain γ) :
    let stage := cartesianChainStage h cartesianWenoWeight (fun j => (cartesianWenoWeight_pos j).le) .lobatto
      (cartesianWenoPoint h (conservedComponents ℝ 4) epsilon u)
    ReconstructionContract stage.samples stage.traces (cartesianChainExterior h) (euler2DDomain γ) time u.get ∧
      SubcellPartitionContract stage.partition := by
  dsimp only
  constructor
  · apply cartesianChain_reconstruction
    · norm_num
    · exact cartesianWenoWeight_pos
    · exact cartesianWenoWeight_sum
    · intro cell
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact cartesianWenoPoint_component_mean h (conservedComponents ℝ 4) epsilon u cell k (fun _ => rfl)
    · exact members
  · exact cartesianChain_partition h _ _ _ _ cartesianWenoWeight_pos

end CFDLean.Exec.FV.Contracts.Blocks

end
