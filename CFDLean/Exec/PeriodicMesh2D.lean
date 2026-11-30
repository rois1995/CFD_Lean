import CFDLean.Exec.FixedMeshRefinement
import CFDLean.Exec.RealScalar
import CFDLean.Discrete.PeriodicMesh2D

/-! Indexed generation and real refinement of periodic rectangular and sheared meshes. -/
namespace CFDLean.Exec.Mesh2D.Periodic

open CFDLean.PeriodicMesh2D

structure Generated (α : Type) (N : ℕ) where
  mesh : Mesh α (N * N) (2 * (N * N)) 0
  centers : Values (Area α) (N * N)
  midpoints : Values (Area α) (2 * (N * N))
  scaleSquared : α

def generate {α : Type} [Scalar α] {N : ℕ} (h : 2 ≤ N) (embed : ℕ → α) (s : α) :
    Generated α N :=
  let one := embed 1
  let q := one / embed N
  let half := Scalar.half (α := α)
  let point := fun i j => (i * q + s * (j * q), j * q)
  { mesh :=
      { volume := Vector.replicate (N * N) (q * q)
        interior := Vector.ofFn fun i =>
          let (d, k) := (faceIndex N).symm i
          ⟨cellIndex N k, cellIndex N (neighbor d k),
            fun he => neighbor_ne h d k ((cellIndex N).injective he.symm),
            if d = 0 then (q, -(s * q)) else (0, q)⟩
        boundary := Vector.ofFn Fin.elim0 }
    centers := Vector.ofFn fun i =>
      let k := (cellIndex N).symm i
      point (embed k.2.val + half) (embed k.1.val + half)
    midpoints := Vector.ofFn fun i =>
      let (d,k) := (faceIndex N).symm i
      if d = 0 then point (embed k.2.val + one) (embed k.1.val + half)
      else point (embed k.2.val + half) (embed k.1.val + one)
    scaleSquared := (q * q) * (one + s * s) }

noncomputable section

/-- Correspondence of all nonempty mesh fields, after translating the typed array indices. -/
theorem geometry_refines {N : ℕ} (h : 2 ≤ N) (s : ℝ) :
    let generated := generate h (fun n => (n : ℝ)) s
    let actual := Mesh2D.geometry generated.mesh
    let expected := (PeriodicMesh2D.geometry h s).reindex (cellIndex N) (faceIndex N) (Equiv.refl _)
    (∀ i, actual.volume i = expected.volume i) ∧
    (∀ f, actual.interfaces.tail f = expected.interfaces.tail f ∧
          actual.interfaces.head f = expected.interfaces.head f ∧
          actual.interiorArea f = expected.interiorArea f) := by
  dsimp only
  constructor
  · intro i
    simp [generate, Mesh2D.geometry, FixedMesh.Geometry.reindex, PeriodicMesh2D.geometry,
      spacing, pow_two]
  · intro f
    cases hf : (faceIndex N).symm f with
    | mk d k =>
      fin_cases d <;> simp [generate, Mesh2D.geometry, FixedMesh.Geometry.reindex,
        Assembly.Interfaces.reindex, PeriodicMesh2D.geometry, interfaces, hf, areaVector, area, spacing]

theorem points_refine {N : ℕ} (h : 2 ≤ N) (s : ℝ) :
    let actual := generate h (fun n => (n : ℝ)) s
    (∀ k, areaVector actual.centers[cellIndex N k] = centroid s k) ∧
    (∀ f, areaVector actual.midpoints[faceIndex N f] = facePoint s f) ∧
    (∀ k : Cell N, actual.scaleSquared = meshScale s k ^ 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro k
    simp [generate, areaVector, centroid, shear, spacing, Scalar.half]
  · rintro ⟨d,k⟩
    fin_cases d <;> simp [generate, areaVector, facePoint, shear, spacing, Scalar.half]
  · intro k
    rw [meshScale_eq h, mul_pow, Real.sq_sqrt (by positivity)]
    simp [generate, spacing, pow_two]

end
end CFDLean.Exec.Mesh2D.Periodic
