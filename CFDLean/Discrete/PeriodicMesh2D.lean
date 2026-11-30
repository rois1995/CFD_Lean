import CFDLean.Discrete.FixedGeometry
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Lifted geometry and periodic incidence of a uniformly sheared square grid. -/
noncomputable section
namespace CFDLean.PeriodicMesh2D
open MeasureTheory Set
open scoped BigOperators

/-- A cell is indexed by row, then column. -/
abbrev Cell (N : ℕ) := Fin N × Fin N
/-- Direction 0 is east and direction 1 is north. -/
abbrev Face (N : ℕ) := Fin 2 × Cell N

def cellIndex (N : ℕ) : Cell N ≃ Fin (N * N) := finProdFinEquiv

def faceIndex (N : ℕ) : Face N ≃ Fin (2 * (N * N)) :=
  (Equiv.prodCongr (Equiv.refl _) (cellIndex N)).trans finProdFinEquiv

def neighbor {N : ℕ} (direction : Fin 2) : Equiv.Perm (Cell N) :=
  if direction = 0 then Equiv.prodCongr (Equiv.refl _) (finRotate N)
  else Equiv.prodCongr (finRotate N) (Equiv.refl _)

private theorem rotate_value {N : ℕ} (h : 2 ≤ N) (i : Fin N) :
    (finRotate N i).val = (i.val + 1) % N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one]

private theorem rotate_ne {N : ℕ} (h : 2 ≤ N) (i : Fin N) : finRotate N i ≠ i := by
  intro eq
  have hv := congrArg Fin.val eq
  rw [rotate_value h] at hv
  have hi := i.isLt
  by_cases hn : i.val + 1 < N
  · rw [Nat.mod_eq_of_lt hn] at hv
    omega
  · have he : i.val + 1 = N := by omega
    rw [he, Nat.mod_self] at hv
    omega

theorem neighbor_ne {N : ℕ} (h : 2 ≤ N) (d : Fin 2) (k : Cell N) : neighbor d k ≠ k := by
  intro he
  fin_cases d
  · exact rotate_ne h k.2 (congrArg Prod.snd he)
  · exact rotate_ne h k.1 (congrArg Prod.fst he)

def interfaces {N : ℕ} (h : 2 ≤ N) : Assembly.Interfaces (Cell N) (Face N) (Fin 0) where
  tail := Prod.snd
  head f := neighbor f.1 f.2
  distinct f := (neighbor_ne h f.1 f.2).symm
  owner := Fin.elim0

theorem index_records {N : ℕ} (h : 2 ≤ N) (d : Fin 2) (k : Cell N) :
    (cellIndex N k).val = k.2.val + N * k.1.val ∧
    (faceIndex N (d, k)).val = (cellIndex N k).val + N * N * d.val ∧
    (interfaces h).tail (d, k) = k ∧
    ((interfaces h).head (d, k)).1.val = (if d = 0 then k.1.val else (k.1.val + 1) % N) ∧
    ((interfaces h).head (d, k)).2.val = (if d = 0 then (k.2.val + 1) % N else k.2.val) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> fin_cases d <;>
    simp [interfaces, neighbor, Fin.val_add]

def spacing (N : ℕ) : ℝ := 1 / (N : ℝ)

private theorem spacing_pos {N : ℕ} (h : 2 ≤ N) : 0 < spacing N := by
  have : 0 < N := by omega
  unfold spacing
  positivity

def shear (s : ℝ) (x : Vector 2) : Vector 2 := ![x 0 + s * x 1, x 1]

def vertex (N : ℕ) (s : ℝ) (i j : ℕ) : Vector 2 :=
  shear s ![(i : ℝ) * spacing N, (j : ℝ) * spacing N]

def centroid {N : ℕ} (s : ℝ) (k : Cell N) : Vector 2 :=
  shear s ![(k.2.val + 1/2 : ℝ) * spacing N, (k.1.val + 1/2 : ℝ) * spacing N]

def facePoint {N : ℕ} (s : ℝ) (f : Face N) : Vector 2 :=
  let i : ℝ := f.2.2.val
  let j : ℝ := f.2.1.val
  let q := spacing N
  if f.1 = 0 then shear s ![(i + 1) * q, (j + 1/2) * q]
  else shear s ![(i + 1/2) * q, (j + 1) * q]

def area (N : ℕ) (s : ℝ) (d : Fin 2) : Vector 2 :=
  if d = 0 then ![spacing N, -(s * spacing N)] else ![0, spacing N]

def geometry {N : ℕ} (h : 2 ≤ N) (s : ℝ) : FixedMesh.Geometry 2 (Cell N) (Face N) (Fin 0) where
  interfaces := interfaces h
  volume _ := spacing N ^ 2
  interiorArea f := area N s f.1
  boundaryArea := Fin.elim0

theorem closure {N : ℕ} (h : 2 ≤ N) (s : ℝ) (k : Cell N) :
    FixedMesh.residual (geometry h s).interfaces (geometry h s).interiorArea (geometry h s).boundaryArea k = 0 := by
  have perm (d : Fin 2) :
      (∑ c : Cell N, if neighbor d c = k then area N s d else 0) =
        ∑ c : Cell N, if c = k then area N s d else 0 := by
    apply Fintype.sum_equiv (neighbor d)
    intro c
    rfl
  have dir (d : Fin 2) :
      (∑ c : Cell N, FixedMesh.interior (geometry h s).interfaces (d, c) (area N s d) k) = 0 := by
    change (∑ c : Cell N, ((if c = k then area N s d else 0) -
      (if neighbor d c = k then area N s d else 0))) = 0
    rw [Finset.sum_sub_distrib, perm, sub_self]
  rw [FixedMesh.residual, Fintype.sum_prod_type]
  change (∑ d : Fin 2, ∑ c : Cell N,
    FixedMesh.interior (geometry h s).interfaces (d,c) (area N s d) k) +
    (∑ b : Fin 0, if (geometry h s).interfaces.owner b = k then (geometry h s).boundaryArea b else 0) = 0
  simp [dir]

theorem orientation_reindex {N : ℕ} (h : 2 ≤ N) (s : ℝ) {C I B : Type*}
    (c : Cell N ≃ C) (f : Face N ≃ I) (b : Fin 0 ≃ B) (j : Face N) :
    ((geometry h s).reindex c f b).interfaces.tail (f j) = c j.2 ∧
    ((geometry h s).reindex c f b).interfaces.head (f j) = c (neighbor j.1 j.2) ∧
    ((geometry h s).reindex c f b).interiorArea (f j) = area N s j.1 := by
  simp [FixedMesh.Geometry.reindex, Assembly.Interfaces.reindex, geometry, interfaces]

def vertices {N : ℕ} (s : ℝ) (k : Cell N) : Fin 4 → Vector 2 :=
  let i := k.2.val
  let j := k.1.val
  ![vertex N s i j, vertex N s (i+1) j, vertex N s (i+1) (j+1), vertex N s i (j+1)]

def edge {N : ℕ} (s : ℝ) (k : Cell N) (l : Fin 4) : Set (Vector 2) :=
  segment ℝ (vertices s k l) (vertices s k (finRotate 4 l))

def tangent {N : ℕ} (s : ℝ) (k : Cell N) (l : Fin 4) : Vector 2 :=
  vertices s k (finRotate 4 l) - vertices s k l

theorem midpoint {N : ℕ} (s : ℝ) (f : Face N) :
    let l : Fin 4 := if f.1 = 0 then 1 else 2
    facePoint s f = (1/2 : ℝ) • (vertices s f.2 l + vertices s f.2 (finRotate 4 l)) := by
  rcases f with ⟨d,k⟩
  funext i
  fin_cases d <;> fin_cases i <;>
    norm_num [facePoint, vertices, vertex, shear, finRotate_apply] <;> ring

theorem midpoint_in_edge {N : ℕ} (s : ℝ) (f : Face N) :
    facePoint s f ∈ edge s f.2 (if f.1 = 0 then 1 else 2) := by
  rw [midpoint, edge]
  simpa only [midpoint_eq_smul_add, invOf_eq_inv, one_div] using
    (midpoint_mem_segment (𝕜 := ℝ) (vertices s f.2 (if f.1 = 0 then 1 else 2))
      (vertices s f.2 (finRotate 4 (if f.1 = 0 then 1 else 2))))

private theorem tangent_values {N : ℕ} (s : ℝ) (k : Cell N) (l : Fin 4) :
    tangent s k l = (![
      ![spacing N,0], ![s * spacing N,spacing N],
      ![-spacing N,0], ![-(s * spacing N),-spacing N]] : Fin 4 → Vector 2) l := by
  funext i
  fin_cases l <;> fin_cases i <;>
    norm_num [tangent, vertices, vertex, shear, finRotate_apply] <;> ring

theorem rotated_area {N : ℕ} (s : ℝ) (f : Face N) :
    let t := tangent s f.2 (if f.1 = 0 then 1 else 2)
    area N s f.1 = ![t 1, -t 0] := by
  rcases f with ⟨d,k⟩
  fin_cases d <;> simp [area, tangent_values]

def edgeLength {N : ℕ} (s : ℝ) (k : Cell N) (l : Fin 4) : ℝ :=
  Real.sqrt ((tangent s k l 0)^2 + (tangent s k l 1)^2)

def meshScale {N : ℕ} (s : ℝ) (k : Cell N) : ℝ :=
  max (max (edgeLength s k 0) (edgeLength s k 1))
      (max (edgeLength s k 2) (edgeLength s k 3))

theorem meshScale_eq {N : ℕ} (h : 2 ≤ N) (s : ℝ) (k : Cell N) :
    meshScale s k = spacing N * Real.sqrt (1 + s^2) := by
  have hq := spacing_pos h
  have hlong : Real.sqrt ((s * spacing N)^2 + spacing N^2) = spacing N * Real.sqrt (1 + s^2) := by
    rw [show (s * spacing N)^2 + spacing N^2 = spacing N^2 * (1 + s^2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq.le]
  have hle : spacing N ≤ spacing N * Real.sqrt (1 + s^2) := by
    have hs : 1 ≤ Real.sqrt (1+s^2) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1+s^2 by nlinarith [sq_nonneg s])
    simpa using mul_le_mul_of_nonneg_left hs hq.le
  simp [meshScale, edgeLength, tangent_values, Real.sqrt_sq hq.le, hlong, max_eq_right hle]

/-- Coordinate bounds of a lifted cell before shear. -/
def lower {N : ℕ} (k : Cell N) : Vector 2 :=
  ![(k.2.val : ℝ) * spacing N, (k.1.val : ℝ) * spacing N]

def upper {N : ℕ} (k : Cell N) : Vector 2 :=
  ![(k.2.val + 1 : ℝ) * spacing N, (k.1.val + 1 : ℝ) * spacing N]

def cellSet {N : ℕ} (s : ℝ) (k : Cell N) : Set (Vector 2) :=
  shear s '' Icc (lower k) (upper k)

private theorem shear_continuous (s : ℝ) : Continuous (shear s) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_apply 0).add (continuous_const.mul (continuous_apply 1))
  · exact continuous_apply 1

private def shearEquiv (s : ℝ) : Vector 2 ≃ᵐ Vector 2 where
  toFun := shear s
  invFun := shear (-s)
  left_inv x := by
    funext i
    fin_cases i <;> simp [shear]
  right_inv x := by
    funext i
    fin_cases i <;> simp [shear]
  measurable_toFun := (shear_continuous s).measurable
  measurable_invFun := (shear_continuous (-s)).measurable

private theorem matrix_preserving (M : Matrix (Fin 2) (Fin 2) ℝ) (hd : M.det = 1) :
    MeasurePreserving (M.toLin' : Vector 2 → Vector 2) volume volume := by
  refine ⟨(LinearMap.continuous_on_pi _).measurable, ?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hd]; norm_num), hd]
  simp

private theorem shear_preserving (s : ℝ) : MeasurePreserving (shear s) volume volume := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1,s;0,1]
  have he : (Matrix.toLin' M : Vector 2 → Vector 2) = shear s := by
    funext x i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, shear]
  rw [← he]
  exact matrix_preserving M (by simp [M, Matrix.det_fin_two])

private theorem box_width {N : ℕ} (k : Cell N) (i : Fin 2) :
    upper k i - lower k i = spacing N := by
  fin_cases i <;> simp [upper, lower] <;> ring

theorem volume_geometry {N : ℕ} (h : 2 ≤ N) (s : ℝ) (k : Cell N) :
    volume (cellSet s k) ≠ ⊤ ∧
    (volume (cellSet s k)).toReal = (geometry h s).volume k ∧
    (geometry h s).volume k = spacing N ^ 2 ∧ 0 < (geometry h s).volume k := by
  have hs : volume (cellSet s k) = ENNReal.ofReal (spacing N) ^ 2 := by
    have he : MeasurableEmbedding (shear s) := (shearEquiv s).measurableEmbedding
    have hm : volume (cellSet s k) = volume (Icc (lower k) (upper k)) := by
      unfold cellSet
      calc
        _ = Measure.map (shear s) volume (shear s '' Icc (lower k) (upper k)) := by
          rw [(shear_preserving s).map_eq]
        _ = _ := by rw [he.map_apply, Set.preimage_image_eq _ he.injective]
    rw [hm, Real.volume_Icc_pi]
    simp [box_width, pow_two]
  rw [hs]
  have hq := spacing_pos h
  simp [geometry, ENNReal.toReal_pow, ENNReal.toReal_ofReal hq.le, pow_pos hq]

theorem position_integrable {N : ℕ} (s : ℝ) (k : Cell N) :
    IntegrableOn id (cellSet s k) volume :=
  continuous_id.continuousOn.integrableOn_compact
    (isCompact_Icc.image (shear_continuous s))

private theorem center_sum {N : ℕ} (s : ℝ) (k : Cell N) :
    centroid s k + centroid s k = shear s (lower k + upper k) := by
  funext i
  fin_cases i <;> simp [centroid, shear, lower, upper] <;> ring

private theorem reflect_cell {N : ℕ} (s : ℝ) (k : Cell N) :
    (fun x => centroid s k + centroid s k - x) '' cellSet s k = cellSet s k := by
  let center := centroid s k + centroid s k
  have hm {x : Vector 2} (hx : x ∈ cellSet s k) : center - x ∈ cellSet s k := by
    obtain ⟨z, hz, rfl⟩ := hx
    refine ⟨lower k + upper k - z, ?_, ?_⟩
    · refine ⟨fun i => ?_, fun i => ?_⟩
      · change lower k i ≤ lower k i + upper k i - z i
        exact le_sub_iff_add_le.mpr (by linarith [hz.2 i])
      · change lower k i + upper k i - z i ≤ upper k i
        exact sub_le_iff_le_add.mpr (by linarith [hz.1 i])
    · rw [show center = shear s (lower k + upper k) from center_sum s k]
      funext i
      fin_cases i
      · simp [shear]
        ring
      · simp [shear]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hm hy
  · intro hx
    exact ⟨center - x, hm hx, sub_sub_cancel _ _⟩

theorem centroid_integral {N : ℕ} (h : 2 ≤ N) (s : ℝ) (k : Cell N) :
    ((volume (cellSet s k)).toReal)⁻¹ • (∫ x in cellSet s k, x) = centroid s k := by
  let center := centroid s k + centroid s k
  let f : Vector 2 ≃ᵐ Vector 2 := (MeasurableEquiv.neg (Vector 2)).trans (MeasurableEquiv.addLeft center)
  have hn : MeasurePreserving (fun x : Vector 2 => -x) volume volume := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-1,0;0,-1]
    have hm : (Matrix.toLin' M : Vector 2 → Vector 2) = fun x => -x := by
      funext x i
      fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, M]
    rw [← hm]
    exact matrix_preserving M (by simp [M, Matrix.det_fin_two])
  have hf : MeasurePreserving (fun x : Vector 2 => center - x) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure (Vector 2)) center).comp hn
  have he : MeasurableEmbedding (fun x : Vector 2 => center - x) := by
    have eq : (f : Vector 2 → Vector 2) = fun x => center - x := by
      funext x
      change center + -x = center - x
      rw [sub_eq_add_neg]
    rw [← eq]
    exact f.measurableEmbedding
  have hI := hf.setIntegral_image_emb he id (cellSet s k)
  rw [reflect_cell] at hI
  simp only [id_eq] at hI
  have hi : IntegrableOn (fun x : Vector 2 => x) (cellSet s k) volume := position_integrable s k
  have hv := volume_geometry h s k
  rw [integral_sub (integrableOn_const hv.1) hi, setIntegral_const] at hI
  have hvol : (volume (cellSet s k)).toReal ≠ 0 := ne_of_gt (hv.2.1 ▸ hv.2.2.2)
  funext i
  have hx := congrFun hI i
  simp only [Measure.real, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, center, Pi.add_apply] at hx ⊢
  apply (inv_mul_eq_iff_eq_mul₀ hvol).2
  linarith

end CFDLean.PeriodicMesh2D
