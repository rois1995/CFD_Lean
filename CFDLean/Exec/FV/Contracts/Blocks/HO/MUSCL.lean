import CFDLean.Exec.LimiterRefinement
import CFDLean.Exec.FV.Reconstruction1D
import CFDLean.Exec.FV.Reconstruction2D
import CFDLean.Exec.PeriodicMUSCLRefinement

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

private theorem halfSlope_between (d slope : ℝ) (same : 0 ≤ slope * d)
    (bound : |slope| ≤ 2 * |d|) : slope / 2 ∈ Set.Icc (min 0 d) (max 0 d) := by
  rcases lt_trichotomy d 0 with neg | zero | pos
  · have hs : slope ≤ 0 := nonpos_of_mul_nonneg_left same neg
    rw [abs_of_nonpos hs, abs_of_neg neg] at bound
    rw [min_eq_right neg.le, max_eq_left neg.le]
    exact ⟨by linarith, by linarith⟩
  · subst d
    simp only [abs_zero, mul_zero, abs_nonpos_iff] at bound
    simp [bound]
  · have hs : 0 ≤ slope := nonneg_of_mul_nonneg_left same pos
    rw [abs_of_nonneg hs, abs_of_pos pos] at bound
    rw [min_eq_left pos.le, max_eq_right pos.le]
    exact ⟨by linarith, by linarith⟩

/-- The selected limiter bounds each midpoint by its two neighboring means. -/
theorem limited_midpoints_mem (limiter : Limiter) (limited : limiter ≠ .none) (l u r : ℝ) :
    let half := limiterSlope limiter (u - l) (r - u) / 2
    u - half ∈ Set.Icc (min l u) (max l u) ∧ u + half ∈ Set.Icc (min u r) (max u r) := by
  dsimp only
  rw [limiterSlope_eq]
  let slope := limiter.slopeFn (u - l) (r - u)
  have ⟨hl, hr, al, ar⟩ := ((limiter.slopeBounded limited).mono limiter.theta_le_two) (u - l) (r - u)
  have left := halfSlope_between (u - l) slope hl al
  have right := halfSlope_between (r - u) slope hr ar
  constructor
  · rcases le_total l u with h | h
    · rw [min_eq_left h, max_eq_right h]
      rw [min_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr h)] at left
      exact ⟨by linarith [left.2], by linarith [left.1]⟩
    · rw [min_eq_right h, max_eq_left h]
      rw [min_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonpos.mpr h)] at left
      exact ⟨by linarith [left.2], by linarith [left.1]⟩
  · rcases le_total u r with h | h
    · rw [min_eq_left h, max_eq_right h]
      rw [min_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr h)] at right
      exact ⟨by linarith [right.1], by linarith [right.2]⟩
    · rw [min_eq_right h, max_eq_left h]
      rw [min_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonpos.mpr h)] at right
      exact ⟨by linarith [right.1], by linarith [right.2]⟩

/-- On a uniform line the canonical kernel uses the ordinary backward and forward differences. -/
theorem uniform_muscl_midpoints {n : ℕ} (width : ℝ) (positive : 0 < width)
    (limiter : Limiter) (u : Fin n → ℝ) (cell : Fin n) (side : Bool) :
    let half := limiterSlope limiter (u cell - u (prevIdx cell)) (u (nextIdx cell) - u cell) / 2
    Periodic1D.muscl (width := fun _ : Fin n => width) (unitArea := 1)
      (limiterSlope limiter) u cell (cell, side) =
      if side then u cell + half else u cell - half := by
  have scale : (2 : ℝ) * width / (width + width) = 1 := by field_simp [positive.ne']; ring
  cases side <;> simp [Periodic1D.muscl, Internal.muscl1D, Internal.ArithmeticProfile.unscaledDifferences,
    show (Scalar.two : ℝ) = 2 from rfl, scale]

theorem uniform_muscl_mean {n : ℕ} (width : ℝ) (positive : 0 < width)
    (limiter : Limiter) (u : Fin n → ℝ) (cell : Fin n) :
    let trace := Periodic1D.muscl (width := fun _ : Fin n => width) (unitArea := 1)
      (limiterSlope limiter) u cell
    (trace (cell, false) + trace (cell, true)) / 2 = u cell := by
  dsimp only
  rw [uniform_muscl_midpoints width positive, uniform_muscl_midpoints width positive]
  simp

theorem uniform_muscl_trace_mem {n : ℕ} (width : ℝ) (positive : 0 < width)
    (limiter : Limiter) (limited : limiter ≠ .none) (u : Fin n → ℝ)
    {lo hi : ℝ} (means : ∀ c, u c ∈ Set.Icc lo hi) (cell : Fin n) (side : Bool) :
    Periodic1D.muscl (width := fun _ : Fin n => width) (unitArea := 1)
      (limiterSlope limiter) u cell (cell, side) ∈ Set.Icc lo hi := by
  rw [uniform_muscl_midpoints width positive]
  obtain ⟨left, right⟩ := limited_midpoints_mem limiter limited (u (prevIdx cell)) (u cell) (u (nextIdx cell))
  cases side
  · exact ⟨(le_min (means _).1 (means _).1).trans left.1, left.2.trans (max_le (means _).2 (means _).2)⟩
  · exact ⟨(le_min (means _).1 (means _).1).trans right.1, right.2.trans (max_le (means _).2 (means _).2)⟩

/-- An unlimited centered slope can leave the interval on an actual uniform midpoint trace. -/
theorem unlimited_muscl_trace_outside :
    ¬ Periodic1D.muscl (width := fun _ : Fin 3 => (1 : ℝ)) (unitArea := 1)
      (limiterSlope .none) (fun j => if j.val = 2 then 1 else 0) 1 (1, false) ∈ Set.Icc 0 1 := by
  rw [uniform_muscl_midpoints 1 zero_lt_one, limiterSlope_eq]
  norm_num [Limiter.slopeFn, CFDLean.Scalar.FiniteVolume.centralSlope, prevIdx, nextIdx, Set.mem_Icc]

open Mesh2D.PeriodicMUSCL (Grid)
open CFDLean.PeriodicMesh2D (Cell Face cellIndex faceIndex neighbor)

private def directionalNeighbors {n : ℕ} (d : Fin 2) (cell : Cell n) : Cell n × Cell n :=
  if d == 0 then ((cell.1, prevIdx cell.2), (cell.1, nextIdx cell.2))
  else ((prevIdx cell.1, cell.2), (nextIdx cell.1, cell.2))

/-- The selected Cartesian kernel reads the same limited slope for both opposing sides. -/
theorem directional_muscl_midpoints {n : ℕ} (g : Grid ℝ n)
    (t : Indexed2D.Topology ℝ (n * n) (2 * (n * n)) 0)
    (limiter : Limiter) (u : Fin (n * n) → ℝ) (cell : Cell n) (face : Face n) (side : Bool) :
    let center := u (cellIndex n cell)
    let adjacent := directionalNeighbors face.1 cell
    let half := limiterSlope limiter (center - u (cellIndex n adjacent.1))
      (u (cellIndex n adjacent.2) - center) / 2
    Reconstruction2D.directional g t limiter u (cellIndex n cell) (.inl (faceIndex n face, side)) =
      if side then center - half else center + half := by
  obtain ⟨d, row, col⟩ := face
  obtain ⟨i, j⟩ := cell
  fin_cases d <;> cases side <;>
    simp [Reconstruction2D.directional, Reconstruction2D.directionalNeighbors, directionalNeighbors, show (Scalar.two : ℝ) = 2 from rfl]

/-- At each direction the two actual traces average to the mean. -/
theorem directional_muscl_mean {n : ℕ} (g : Grid ℝ n)
    (t : Indexed2D.Topology ℝ (n * n) (2 * (n * n)) 0)
    (limiter : Limiter) (u : Fin (n * n) → ℝ) (d : Fin 2) (cell : Cell n) :
    let trace := Reconstruction2D.directional g t limiter u (cellIndex n cell)
    (trace (.inl (faceIndex n (d, cell), false)) +
      trace (.inl (faceIndex n (d, (neighbor d).symm cell), true))) / 2 =
        u (cellIndex n cell) := by
  dsimp only
  rw [directional_muscl_midpoints g t, directional_muscl_midpoints g t]
  simp

theorem directional_muscl_trace_mem {n : ℕ} (g : Grid ℝ n)
    (t : Indexed2D.Topology ℝ (n * n) (2 * (n * n)) 0)
    (limiter : Limiter) (limited : limiter ≠ .none) (u : Fin (n * n) → ℝ)
    {lo hi : ℝ} (means : ∀ c, u c ∈ Set.Icc lo hi) (cell : Cell n) (face : Face n) (side : Bool) :
    Reconstruction2D.directional g t limiter u (cellIndex n cell) (.inl (faceIndex n face, side)) ∈
      Set.Icc lo hi := by
  rw [directional_muscl_midpoints g t]
  let a := directionalNeighbors face.1 cell
  obtain ⟨left, right⟩ := limited_midpoints_mem limiter limited
    (u (cellIndex n a.1)) (u (cellIndex n cell)) (u (cellIndex n a.2))
  cases side
  · exact ⟨(le_min (means _).1 (means _).1).trans right.1, right.2.trans (max_le (means _).2 (means _).2)⟩
  · exact ⟨(le_min (means _).1 (means _).1).trans left.1, left.2.trans (max_le (means _).2 (means _).2)⟩

abbrev cartesianLinearPairs {n : ℕ} (h : 2 ≤ n) (mode : Mesh2D.PeriodicMUSCL.Mode) (u : Mesh2D.Values ℝ (n * n)) (face : Face n) :=
  let g := Mesh2D.PeriodicMUSCL.realMesh h 0
  let t := Periodic2D.generatedTopology n (fun n => (n : ℝ)) 0
  let z := Mesh2D.PeriodicMUSCL.realSeam h 0
  facePair (m := Indexed2D.mesh g t) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) ()
    (Periodic2D.stageTraces g t z (Periodic2D.advectionModel (0, 0))
      (Reconstruction2D.reconstruct g t z mode 1) u) (.inl (faceIndex n face))

abbrev cartesianBJPairs {n : ℕ} (h : 2 ≤ n) (u : Mesh2D.Values ℝ (n * n)) :=
  cartesianLinearPairs h .musclBJ u

/-- The executed Barth–Jespersen pair satisfies the local stencil bounds on each side. -/
theorem cartesian_barth_jespersen_trace_bounds {n : ℕ} (h : 2 ≤ n)
    (u : Mesh2D.Values ℝ (n * n)) (face : Face n) :
    let data := Mesh2D.PeriodicMUSCL.read u
    let inc := PeriodicScalarMUSCL.incidences 0
    let sides := (CFDLean.PeriodicMesh2D.geometry h 0).interfaces
    cartesianBJPairs h u face ∈ Set.Icc (ScalarMUSCL.stencilMin data inc (sides.tail face),
      ScalarMUSCL.stencilMin data inc (sides.head face)) (ScalarMUSCL.stencilMax data inc (sides.tail face),
      ScalarMUSCL.stencilMax data inc (sides.head face)) := by
  have ref := Mesh2D.PeriodicMUSCL.traces_refine .musclBJ h 0 (0, 0) u face
  change cartesianBJPairs h u face = _ at ref
  rw [ref]
  obtain ⟨l, r⟩ := PeriodicScalarMUSCL.trace_bounds h 0 (Mesh2D.PeriodicMUSCL.read u) face
  exact ⟨⟨l.1, r.1⟩, ⟨l.2, r.2⟩⟩

/-- Opposite midpoint offsets are negatives, even when a periodic incidence crosses the seam. -/
theorem cartesian_linear_pair_mean {n : ℕ} (h : 2 ≤ n) (mode : Mesh2D.PeriodicMUSCL.Mode)
    (u : Mesh2D.Values ℝ (n * n)) (d : Fin 2) (k : Cell n) :
    ((cartesianLinearPairs h mode u (d, k)).1 + (cartesianLinearPairs h mode u (d, (neighbor d).symm k)).2) / 2 =
      u[cellIndex n k] := by
  rw [show cartesianLinearPairs h mode u (d, k) = _ from
      Mesh2D.PeriodicMUSCL.traces_refine mode h 0 (0, 0) u (d, k),
    show cartesianLinearPairs h mode u (d, (neighbor d).symm k) = _ from
      Mesh2D.PeriodicMUSCL.traces_refine mode h 0 (0, 0) u (d, (neighbor d).symm k)]
  have opposite :
      (CFDLean.PeriodicMesh2D.faceOffsets 0 (d, (neighbor d).symm k)).2 =
        -(CFDLean.PeriodicMesh2D.faceOffsets 0 (d, k)).1 := by
    simp [CFDLean.PeriodicMesh2D.faceOffsets, CFDLean.PeriodicMesh2D.faceDisplacement,
      CFDLean.PeriodicMesh2D.displacements, neg_smul]
    split <;> simp
  change _ = u[cellIndex n k]
  simp only [Mesh2D.PeriodicMUSCL.refTraces, ScalarMUSCL.tracesWithFactor,
    FixedMesh.Reconstruction.interiorTracesAt, CFDLean.PeriodicMesh2D.geometry,
    CFDLean.PeriodicMesh2D.interfaces, Equiv.apply_symm_apply, opposite,
    FixedMesh.Reconstruction.evaluateAt, Mesh2D.PeriodicMUSCL.read]
  simp [CFDLean.dot, Fin.sum_univ_two]
  ring

theorem cartesian_barth_jespersen_mean {n : ℕ} (h : 2 ≤ n)
    (u : Mesh2D.Values ℝ (n * n)) (d : Fin 2) (k : Cell n) :
    ((cartesianBJPairs h u (d, k)).1 + (cartesianBJPairs h u (d, (neighbor d).symm k)).2) / 2 =
      u[cellIndex n k] :=
  cartesian_linear_pair_mean h .musclBJ u d k

end CFDLean.Exec.FV.Contracts.Blocks

end
