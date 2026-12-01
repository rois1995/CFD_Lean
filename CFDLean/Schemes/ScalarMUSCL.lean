import CFDLean.Discrete.FixedMeshReconstructionSeam
import CFDLean.Schemes.ScalarAdvectionGeometry

/-! The exact-real Barth–Jespersen factor on four incident reconstruction offsets. -/
noncomputable section
namespace CFDLean.ScalarMUSCL

open FixedMesh.Reconstruction
open scoped BigOperators

variable {C I C' I' : Type*}

def minFour (v : Fin 4 → ℝ) : ℝ := min (min (v 0) (v 1)) (min (v 2) (v 3))

def maxFour (v : Fin 4 → ℝ) : ℝ := max (max (v 0) (v 1)) (max (v 2) (v 3))

private theorem le_minFour {a : ℝ} {v : Fin 4 → ℝ} (h : ∀ j, a ≤ v j) : a ≤ minFour v :=
  le_min (le_min (h 0) (h 1)) (le_min (h 2) (h 3))

private theorem minFour_le (v : Fin 4 → ℝ) (j : Fin 4) : minFour v ≤ v j := by
  fin_cases j <;> simp [minFour, min_le_iff]

private theorem le_maxFour (v : Fin 4 → ℝ) (j : Fin 4) : v j ≤ maxFour v := by
  fin_cases j <;> simp [maxFour, le_max_iff]

def stencilMin (u : C → ℝ) (inc : C → Fin 4 → C × Vector 2) (k : C) : ℝ :=
  min (u k) (minFour fun j => u (inc k j).1)

def stencilMax (u : C → ℝ) (inc : C → Fin 4 → C × Vector 2) (k : C) : ℝ :=
  max (u k) (maxFour fun j => u (inc k j).1)

theorem center_mem (u : C → ℝ) (inc : C → Fin 4 → C × Vector 2) (k : C) :
    stencilMin u inc k ≤ u k ∧ u k ≤ stencilMax u inc k :=
  ⟨min_le_left .., le_max_left ..⟩

theorem neighbor_mem (u : C → ℝ) (inc : C → Fin 4 → C × Vector 2) (k : C) (j : Fin 4) :
    stencilMin u inc k ≤ u (inc k j).1 ∧ u (inc k j).1 ≤ stencilMax u inc k :=
  ⟨(min_le_right ..).trans (minFour_le _ j), (le_maxFour (fun t => u (inc k t).1) j).trans (le_max_right ..)⟩

def candidate (lo u hi δ : ℝ) : ℝ :=
  if 0 < δ then min 1 ((hi - u) / δ)
  else if δ < 0 then min 1 ((lo - u) / δ)
  else 1

/-- Each ordered slot stores the opposite cell label and the offset at this cell. -/
def factorAt (u : C → ℝ) (g : C → Vector 2) (inc : C → Fin 4 → C × Vector 2) (k : C) : ℝ :=
  minFour fun j => candidate (stencilMin u inc k) (u k) (stencilMax u inc k)
    (dot (g k) (inc k j).2)

private theorem candidate_range {lo u hi : ℝ} (hlo : lo ≤ u) (hhi : u ≤ hi) (δ : ℝ) :
    0 ≤ candidate lo u hi δ ∧ candidate lo u hi δ ≤ 1 := by
  unfold candidate
  split
  · rename_i h
    exact ⟨le_min (by norm_num) (div_nonneg (sub_nonneg.mpr hhi) h.le), min_le_left ..⟩
  · split
    · rename_i h
      exact ⟨le_min (by norm_num) (div_nonneg_of_nonpos (sub_nonpos.mpr hlo) h.le),
        min_le_left ..⟩
    · norm_num

theorem factorAt_range (u : C → ℝ) (g : C → Vector 2) (inc : C → Fin 4 → C × Vector 2) (k : C) :
    0 ≤ factorAt u g inc k ∧ factorAt u g inc k ≤ 1 := by
  have hc := center_mem u inc k
  exact ⟨le_minFour fun j => (candidate_range hc.1 hc.2 _).1,
    (minFour_le _ 0).trans (candidate_range hc.1 hc.2 _).2⟩

/-- The factor bounds the trace at every incidence of the cell. -/
theorem factorAt_bound (u : C → ℝ) (g : C → Vector 2) (inc : C → Fin 4 → C × Vector 2)
    (k : C) (j : Fin 4) :
    let t := evaluateAt (u k) (factorAt u g inc k • g k) (inc k j).2
    stencilMin u inc k ≤ t ∧ t ≤ stencilMax u inc k := by
  dsimp only
  let δ := dot (g k) (inc k j).2
  let lo := stencilMin u inc k
  let hi := stencilMax u inc k
  let φ := factorAt u g inc k
  have hc : lo ≤ u k ∧ u k ≤ hi := center_mem u inc k
  have hp : 0 ≤ φ := (factorAt_range u g inc k).1
  have hr : φ ≤ candidate lo (u k) hi δ := minFour_le _ j
  have eval : evaluateAt (u k) (φ • g k) (inc k j).2 = u k + φ * δ := by
    simp [evaluateAt, δ, dot, Fin.sum_univ_two, Pi.smul_apply]
    ring
  change lo ≤ evaluateAt (u k) (φ • g k) (inc k j).2 ∧
    evaluateAt (u k) (φ • g k) (inc k j).2 ≤ hi
  rw [eval]
  rcases lt_trichotomy δ 0 with hn | hz | hpos
  · have hnot : ¬ 0 < δ := not_lt.mpr hn.le
    rw [candidate, ite_eq_right hnot, ite_eq_left hn] at hr
    have low := (le_div_iff_of_neg hn).mp (hr.trans (min_le_right ..))
    have high := mul_nonpos_of_nonneg_of_nonpos hp hn.le
    exact ⟨by linarith, by linarith⟩
  · simpa [hz] using hc
  · rw [candidate, ite_eq_left hpos] at hr
    have high := (le_div_iff₀ hpos).mp (hr.trans (min_le_right ..))
    have low := mul_nonneg hp hpos.le
    exact ⟨by linarith, by linarith⟩

private theorem candidate_one {lo u hi δ : ℝ} (hlo : lo - u ≤ δ) (hhi : δ ≤ hi - u) :
    candidate lo u hi δ = 1 := by
  unfold candidate
  split
  · rename_i h
    exact min_eq_left ((le_div_iff₀ h).mpr (by simpa using hhi))
  · split
    · rename_i h
      exact min_eq_left ((le_div_iff_of_neg h).mpr (by simpa using hlo))
    · rfl

theorem factorAt_one (u : C → ℝ) (g : C → Vector 2) (inc : C → Fin 4 → C × Vector 2) (k : C)
    (h : ∀ j, stencilMin u inc k - u k ≤ dot (g k) (inc k j).2 ∧
      dot (g k) (inc k j).2 ≤ stencilMax u inc k - u k) :
    factorAt u g inc k = 1 := by
  simp [factorAt, minFour, fun j => candidate_one (h j).1 (h j).2]

theorem factorAt_zeroGradient (u : C → ℝ) (inc : C → Fin 4 → C × Vector 2) (k : C) :
    factorAt u (fun _ => 0) inc k = 1 := by
  simp [factorAt, minFour, candidate, dot]

def reindexInc (inc : C → Fin 4 → C × Vector 2) (c : C ≃ C') (k : C') (j : Fin 4) :
    C' × Vector 2 :=
  let slot := inc (c.symm k) j
  (c slot.1, slot.2)

theorem factorAt_reindex (u : C → ℝ) (g : C → Vector 2) (inc : C → Fin 4 → C × Vector 2)
    (c : C ≃ C') (k : C) :
    factorAt (u ∘ c.symm) (g ∘ c.symm) (reindexInc inc c) (c k) = factorAt u g inc k := by
  simp [factorAt, minFour, maxFour, stencilMin, stencilMax, reindexInc]

end CFDLean.ScalarMUSCL
