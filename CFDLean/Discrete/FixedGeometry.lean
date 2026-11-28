import CFDLean.Discrete.FixedMesh

/-! Fixed control-volume geometry and transport under independent relabelings. -/
noncomputable section
namespace CFDLean.FixedMesh

structure Geometry (d : ℕ) (C I B : Type*) where
  interfaces : Assembly.Interfaces C I B
  volume : C → ℝ
  interiorArea : I → Vector d
  boundaryArea : B → Vector d

variable {d : ℕ} {C I B C' I' B' S : Type*}
variable (G : Geometry d C I B) (c : C ≃ C') (e : I ≃ I') (b : B ≃ B')

/-- Relabel the records, keeping each face's physical orientation. -/
def Geometry.reindex : Geometry d C' I' B' where
  interfaces := G.interfaces.reindex c e b
  volume j := G.volume (c.symm j)
  interiorArea j := G.interiorArea (e.symm j)
  boundaryArea j := G.boundaryArea (b.symm j)

theorem Geometry.positive_reindex (positive : ∀ i, 0 < G.volume i) (j : C') :
    0 < (G.reindex c e b).volume j := positive (c.symm j)

variable [DecidableEq C] [DecidableEq C'] [Fintype I] [Fintype I'] [Fintype B] [Fintype B']

/-- FG-R for arbitrary additive commutative groups. Only incidence enters this proof. -/
theorem residual_reindex [AddCommGroup S] (m : Assembly.Interfaces C I B)
    (F : I → S) (H : B → S) (i : C) :
    residual (m.reindex c e b) (F ∘ e.symm) (H ∘ b.symm) (c i) = residual m F H i := by
  unfold residual
  congr 1
  · apply Fintype.sum_equiv e.symm
    intro f
    simp [interior, Assembly.Interfaces.reindex]
  · apply Fintype.sum_equiv b.symm
    intro f
    simp [Assembly.Interfaces.reindex]

theorem Geometry.closure_reindex (i : C)
    (closed : residual G.interfaces G.interiorArea G.boundaryArea i = 0) :
    let G' := G.reindex c e b
    residual G'.interfaces G'.interiorArea G'.boundaryArea (c i) = 0 :=
  (residual_reindex c e b G.interfaces G.interiorArea G.boundaryArea i).trans closed

/-- FG-R for the common Forward Euler step with its physical volume hypothesis. -/
theorem step_reindex [AddCommGroup S] [Module ℝ S] (_positive : ∀ i, 0 < G.volume i)
    (dt : ℝ) (U : C → S) (F : I → S) (H : B → S) (i : C) :
    let G' := G.reindex c e b
    step G'.volume dt (U ∘ c.symm) (residual G'.interfaces (F ∘ e.symm) (H ∘ b.symm)) (c i) =
      step G.volume dt U (residual G.interfaces F H) i := by
  dsimp only
  simp [step, Geometry.reindex, residual_reindex]

end CFDLean.FixedMesh
