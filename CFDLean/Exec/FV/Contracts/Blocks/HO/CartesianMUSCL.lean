import CFDLean.Exec.FV.Contracts.Blocks.HO.CartesianChains
import CFDLean.Exec.FV.Contracts.Blocks.HO.MUSCL

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open CFDLean.PeriodicMesh2D (Cell Face cellIndex faceIndex neighbor)
open Mesh2D (Values)
open scoped BigOperators

variable {n : ℕ} (h : 2 ≤ n)

abbrev cartesianMidpointWeight (_ : Fin 1) : ℝ := 1

/-- Incoming and outgoing points are paired in each of the two Cartesian directions. -/
def cartesianMidpointStage {S : Type} (trace : Fin (n * n) → Fin 2 → Bool → S) :
    ReconstructionStage (cartesianRule h cartesianMidpointWeight) (S := S) :=
  cartesianChainStage h cartesianMidpointWeight (fun _ => zero_le_one) .endpoints
    (fun c l j => trace c (finProdFinEquiv.symm l).1 (j.val == 0))

theorem scalar_cartesian_midpoint_contract (trace : Fin (n * n) → Fin 2 → Bool → ℝ)
    (u : Fin (n * n) → ℝ) {lo hi : ℝ} (time : ℝ)
    (mean : ∀ c d, (trace c d false + trace c d true) / 2 = u c)
    (members : ∀ c d side, trace c d side ∈ Set.Icc lo hi) :
    let stage := cartesianMidpointStage h trace
    ReconstructionContract stage.samples stage.traces (cartesianChainExterior h) (Set.Icc lo hi) time u ∧
      SubcellPartitionContract stage.partition := by
  dsimp only
  constructor
  · apply cartesianChain_reconstruction
    · norm_num
    · exact fun _ => zero_lt_one
    · norm_num
    · intro cell
      let f : Fin 2 × Fin 1 ≃ Fin (2 * 1) := finProdFinEquiv
      change ∑ l : Fin (2 * 1), ((1/2 : ℝ) • ∑ j : Fin 2,
        (1/2 : ℝ) • trace cell (finProdFinEquiv.symm l).1 (j.val == 0)) = _
      rw [← Equiv.sum_comp f, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [f, Equiv.symm_apply_apply, Fin.sum_univ_one, Fin.sum_univ_two]
      change (1/2 : ℝ) * ((1/2 : ℝ) * trace cell 0 true + (1/2 : ℝ) * trace cell 0 false) +
        (1/2 : ℝ) * ((1/2 : ℝ) * trace cell 1 true + (1/2 : ℝ) * trace cell 1 false) = u cell
      linarith only [mean cell 0, mean cell 1]
    · exact fun c l j => members c (finProdFinEquiv.symm l).1 (j.val == 0)
  · exact cartesianChain_partition h _ _ _ _ (fun _ => zero_lt_one)

def directionalCartesianTrace (limiter : Limiter) (u : Fin (n * n) → ℝ) :
    Fin (n * n) → Fin 2 → Bool → ℝ :=
  fun c d side =>
    let cell := (cellIndex n).symm c
    let f := (d, if side then (neighbor d).symm cell else cell)
    Reconstruction2D.directional (Mesh2D.PeriodicMUSCL.realMesh h 0)
      (Periodic2D.generatedTopology n (fun i => (i : ℝ)) 0) limiter u c (.inl (faceIndex n f, side))

theorem scalar_muscl_cartesian_contract (limiter : Limiter) (limited : limiter ≠ .none)
    (u : Fin (n * n) → ℝ) {lo hi : ℝ} (means : ∀ c, u c ∈ Set.Icc lo hi) (time : ℝ) :
    let stage := cartesianMidpointStage h (directionalCartesianTrace h limiter u)
    ReconstructionContract stage.samples stage.traces (cartesianChainExterior h) (Set.Icc lo hi) time u ∧
      SubcellPartitionContract stage.partition := by
  apply scalar_cartesian_midpoint_contract
  · intro c d
    simpa [directionalCartesianTrace] using directional_muscl_mean
      (Mesh2D.PeriodicMUSCL.realMesh h 0) (Periodic2D.generatedTopology n (fun i => (i : ℝ)) 0)
      limiter u d ((cellIndex n).symm c)
  · intro c d side
    let cell := (cellIndex n).symm c
    let f := (d, if side then (neighbor d).symm cell else cell)
    simpa [directionalCartesianTrace, f, cell] using directional_muscl_trace_mem
      (Mesh2D.PeriodicMUSCL.realMesh h 0) (Periodic2D.generatedTopology n (fun i => (i : ℝ)) 0)
      limiter limited u means cell f side

def barthJespersenCartesianTrace (u : Values ℝ (n * n)) :
    Fin (n * n) → Fin 2 → Bool → ℝ :=
  fun c d side =>
    let cell := (cellIndex n).symm c
    if side then (cartesianBJPairs h u (d, (neighbor d).symm cell)).2
    else (cartesianBJPairs h u (d, cell)).1

theorem scalar_barth_jespersen_cartesian_contract (u : Values ℝ (n * n))
    {lo hi : ℝ} (means : ∀ c : Fin (n*n), u[c] ∈ Set.Icc lo hi) (time : ℝ) :
    let stage := cartesianMidpointStage h (barthJespersenCartesianTrace h u)
    ReconstructionContract stage.samples stage.traces (cartesianChainExterior h) (Set.Icc lo hi) time u.get ∧
      SubcellPartitionContract stage.partition := by
  apply scalar_cartesian_midpoint_contract
  · intro c d
    simpa [barthJespersenCartesianTrace, _root_.Vector.get] using
      cartesian_barth_jespersen_mean h u d ((cellIndex n).symm c)
  · intro c d side
    let cell := (cellIndex n).symm c
    let data := Mesh2D.PeriodicMUSCL.read u
    let inc := PeriodicScalarMUSCL.incidences (N := n) 0
    have low (c : Cell n) : lo ≤ ScalarMUSCL.stencilMin data inc c := by
      unfold ScalarMUSCL.stencilMin ScalarMUSCL.minFour
      exact le_min (means _).1 (le_min (le_min (means _).1 (means _).1) (le_min (means _).1 (means _).1))
    have high (c : Cell n) : ScalarMUSCL.stencilMax data inc c ≤ hi := by
      unfold ScalarMUSCL.stencilMax ScalarMUSCL.maxFour
      exact max_le (means _).2 (max_le (max_le (means _).2 (means _).2) (max_le (means _).2 (means _).2))
    cases side
    · have bound := cartesian_barth_jespersen_trace_bounds h u (d, cell)
      exact ⟨(low _).trans bound.1.1, bound.2.1.trans (high _)⟩
    · have bound := cartesian_barth_jespersen_trace_bounds h u (d, (neighbor d).symm cell)
      exact ⟨(low _).trans bound.1.2, bound.2.2.trans (high _)⟩

end CFDLean.Exec.FV.Contracts.Blocks

end
