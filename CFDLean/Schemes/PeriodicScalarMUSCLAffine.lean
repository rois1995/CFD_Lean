import CFDLean.Schemes.PeriodicScalarMUSCL
import Mathlib.Analysis.Convex.Hull

/-! The offset-hull criterion and its affine specialization on nonwrapping charts. -/
noncomputable section
namespace CFDLean.ScalarMUSCL

open FixedMesh.Reconstruction

variable {C : Type*}

def offsetHull (D : Fin 4 → Vector 2) : Set (Vector 2) :=
  convexHull ℝ (insert 0 (Set.range D))

/-- If the unlimited neighbor increments already bound the offsets, no limiting is needed. -/
theorem factorAt_of_hull (u : C → ℝ) (g : C → Vector 2) (inc : C → Fin 4 → C × Vector 2)
    (k : C) (D : Fin 4 → Vector 2)
    (hD : ∀ j, dot (g k) (D j) = u (inc k j).1 - u k)
    (hull : ∀ j, (inc k j).2 ∈ offsetHull D) :
    factorAt u g inc k = 1 := by
  let L : Vector 2 →ₗ[ℝ] ℝ :=
    { toFun := dot (g k)
      map_add' := by
        intro x y
        simp [dot, Fin.sum_univ_two, Pi.add_apply]
        ring
      map_smul' := by
        intro a x
        simp [dot, Fin.sum_univ_two, Pi.smul_apply]
        ring }
  let interval := Set.Icc (stencilMin u inc k - u k) (stencilMax u inc k - u k)
  have incl : insert 0 (Set.range D) ⊆ L ⁻¹' interval := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · have h := center_mem u inc k
      change stencilMin u inc k - u k ≤ L 0 ∧ L 0 ≤ stencilMax u inc k - u k
      rw [map_zero]
      exact ⟨sub_nonpos.mpr h.1, sub_nonneg.mpr h.2⟩
    · obtain ⟨j, rfl⟩ := hx
      have h := neighbor_mem u inc k j
      change stencilMin u inc k - u k ≤ dot (g k) (D j) ∧
        dot (g k) (D j) ≤ stencilMax u inc k - u k
      rw [hD]
      exact ⟨sub_le_sub_right h.1 _, sub_le_sub_right h.2 _⟩
  have convex : Convex ℝ (L ⁻¹' interval) :=
    (convex_Icc _ _).linear_preimage L
  exact factorAt_one u g inc k fun j => convexHull_min incl convex (hull j)

end CFDLean.ScalarMUSCL

namespace CFDLean.PeriodicScalarMUSCL

open PeriodicMesh2D FixedMesh.Reconstruction ScalarMUSCL

variable {N : ℕ}

def neighborDisplacement (s : ℝ) (k : Cell N) : Fin 4 → Vector 2 :=
  ![(displacements s k).1, -(displacements s k).1,
    (displacements s k).2, -(displacements s k).2]

theorem half_incidenceOffset (s : ℝ) (k : Cell N) (j : Fin 4) :
    (incidences s k j).2 = (1/2 : ℝ) • neighborDisplacement s k j := by
  fin_cases j <;> simp [incidences, neighborDisplacement, faceOffsets, faceDisplacement,
    displacements, neg_smul]

theorem offsets_in_hull (s : ℝ) (k : Cell N) (j : Fin 4) :
    (incidences s k j).2 ∈ offsetHull (neighborDisplacement s k) := by
  let D := neighborDisplacement s k
  have hz : (0 : Vector 2) ∈ offsetHull D :=
    subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hd : D j ∈ offsetHull D :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_range_self j))
  rw [half_incidenceOffset]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem hz hd ⟨by norm_num, by norm_num⟩

def CardinalChart (k : Cell N) : Prop :=
  1 ≤ k.2.val ∧ 1 ≤ k.1.val ∧ Nonwrapping k

private theorem predecessor_in_chart (h : 2 ≤ N) (x y : Fin N) (hx : 1 ≤ x.val)
    (hxy : x.val = (y.val + 1) % N) : y.val ≤ N - 2 := by
  have hy := y.isLt
  by_contra! hwrap
  have hN : y.val + 1 = N := by omega
  rw [hN, Nat.mod_self] at hxy
  omega

theorem chart_neighborDisplacement (h : 2 ≤ N) (s : ℝ) (k : Cell N) (hk : CardinalChart k)
    (j : Fin 4) :
    neighborDisplacement s k j = centroid s (incidences s k j).1 - centroid s k := by
  have east := congrArg Prod.fst (chart_displacements h s k hk.2.2)
  have north := congrArg Prod.snd (chart_displacements h s k hk.2.2)
  fin_cases j
  · exact east
  · let w := (neighbor 0).symm k
    have ids := (index_records h 0 w).2.2.2
    have row : k.1.val = w.1.val := by simpa [interfaces, w] using ids.1
    have col : k.2.val = (w.2.val + 1) % N := by simpa [interfaces, w] using ids.2
    have hw : Nonwrapping w := ⟨predecessor_in_chart h _ _ hk.1 col, row ▸ hk.2.2.2⟩
    have hd := congrArg Prod.fst (chart_displacements h s w hw)
    change ![spacing N, 0] = centroid s (neighbor 0 w) - centroid s w at hd
    rw [show neighbor 0 w = k by simp [w]] at hd
    change -(![spacing N, 0] : Vector 2) = centroid s w - centroid s k
    rw [hd, neg_sub]
  · exact north
  · let w := (neighbor 1).symm k
    have ids := (index_records h 1 w).2.2.2
    have row : k.1.val = (w.1.val + 1) % N := by simpa [interfaces, w] using ids.1
    have col : k.2.val = w.2.val := by simpa [interfaces, w] using ids.2
    have hw : Nonwrapping w := ⟨col ▸ hk.2.2.1, predecessor_in_chart h _ _ hk.2.1 row⟩
    have hd := congrArg Prod.snd (chart_displacements h s w hw)
    change ![s * spacing N, spacing N] = centroid s (neighbor 1 w) - centroid s w at hd
    rw [show neighbor 1 w = k by simp [w]] at hd
    change -(![s * spacing N, spacing N] : Vector 2) = centroid s w - centroid s k
    rw [hd, neg_sub]

/-- Only the cell and its four neighbors are assumed to sample the same affine function. -/
def AffineSamples (s A : ℝ) (β : Vector 2) (u : Cell N → ℝ) (k : Cell N) : Prop :=
  u k = A + dot β (centroid s k) ∧
    ∀ j, let x := (incidences s k j).1; u x = A + dot β (centroid s x)

theorem rawGradient_affine (h : 2 ≤ N) (s A : ℝ) (β : Vector 2) (u : Cell N → ℝ)
    (k : Cell N) (hk : CardinalChart k) (hu : AffineSamples s A β u k) :
    rawGradient h s u k = β := by
  have east := hu.2 0
  have north := hu.2 2
  change u (sampleLabels k).1 = A + dot β (centroid s (sampleLabels k).1) at east
  change u (sampleLabels k).2 = A + dot β (centroid s (sampleLabels k).2) at north
  calc
    rawGradient h s u k =
        rawGradient h s (fun j => A + dot β (centroid s j)) k := by
      simp only [rawGradient, gradientAt, hu.1, east, north]
    _ = β := gradientAt_affine_chart h s A β k hk.2.2 _

theorem factor_affine (h : 2 ≤ N) (s A : ℝ) (β : Vector 2) (u : Cell N → ℝ)
    (k : Cell N) (hk : CardinalChart k) (hu : AffineSamples s A β u k) :
    factor h s u k = 1 := by
  apply factorAt_of_hull u (rawGradient h s u) (incidences s) k (neighborDisplacement s k)
    _ (offsets_in_hull s k)
  intro j
  rw [rawGradient_affine h s A β u k hk hu, chart_neighborDisplacement h s k hk j, hu.1, hu.2 j]
  simp [dot, Fin.sum_univ_two, Pi.sub_apply]
  ring

theorem traces_affine (h : 2 ≤ N) (s A : ℝ) (β : Vector 2) (u : Cell N → ℝ) (f : Face N)
    (ht : CardinalChart f.2) (hh : CardinalChart (neighbor f.1 f.2))
    (ut : AffineSamples s A β u f.2) (uh : AffineSamples s A β u (neighbor f.1 f.2)) :
    traces h s u f = (A + dot β (facePoint s f), A + dot β (facePoint s f)) := by
  have off : OffSeam f := by
    unfold OffSeam
    split
    · exact ht.2.2.1
    · exact ht.2.2.2
  have chart : ChartLocal f := ⟨off, ht.2.2, hh.2.2⟩
  simp only [traces, tracesWithFactor, interiorTracesAt, geometry, interfaces,
    factor_affine h s A β u _ ht ut, factor_affine h s A β u _ hh uh, one_smul,
    rawGradient_affine h s A β u _ ht ut, rawGradient_affine h s A β u _ hh uh, ut.1, uh.1,
    chart_faceOffsets h s f chart]
  apply Prod.ext <;> simp only [evaluateAt, dot, Fin.sum_univ_two, Pi.sub_apply] <;> ring

end CFDLean.PeriodicScalarMUSCL
