import CFDLean.Discrete.FixedGeometry

/-! Exact scalar linear reconstruction at supplied points on a fixed 2D mesh. -/
noncomputable section
namespace CFDLean.FixedMesh.Reconstruction

/-- Points for reconstruction. Incidence and area vectors remain in the fixed mesh. -/
structure Points (C I B : Type*) where
  centroid : C → Vector 2
  interior : I → Vector 2
  boundary : B → Vector 2

variable {C I B C' I' B' : Type*}

/-- The oriented determinant of the two sample displacements about the cell centroid. -/
def determinant (x : C → Vector 2) (i : C) (stencil : C × C) : ℝ :=
  let d := x stencil.1 - x i
  let e := x stencil.2 - x i
  d 0 * e 1 - d 1 * e 0

def ValidStencil (x : C → Vector 2) (i : C) (stencil : C × C) : Prop :=
  determinant x i stencil ≠ 0

/-- Solve the two displacement equations on a certified non-collinear stencil. -/
def gradient (x : C → Vector 2) (u : C → ℝ) (i : C) (stencil : C × C)
    (_valid : ValidStencil x i stencil) : Vector 2 :=
  let d := x stencil.1 - x i
  let e := x stencil.2 - x i
  let r := u stencil.1 - u i
  let s := u stencil.2 - u i
  let det := determinant x i stencil
  ![(e 1 * r - d 1 * s) / det, (d 0 * s - e 0 * r) / det]

/-- Evaluate using any supplied gradient and the displacement from this cell's centroid. -/
def evaluate (x : C → Vector 2) (u : C → ℝ) (g : C → Vector 2) (i : C) (p : Vector 2) : ℝ :=
  u i + dot (g i) (p - x i)

/-- The first trace is at the tail, the second at the head, with a common physical face point. -/
def interiorTraces (p : Points C I B) (m : Assembly.Interfaces C I B)
    (u : C → ℝ) (g : C → Vector 2) (f : I) : ℝ × ℝ :=
  (evaluate p.centroid u g (m.tail f) (p.interior f),
   evaluate p.centroid u g (m.head f) (p.interior f))

/-- Reconstruct the boundary owner only. Exterior data belongs to the boundary realization. -/
def boundaryTrace (p : Points C I B) (m : Assembly.Interfaces C I B)
    (u : C → ℝ) (g : C → Vector 2) (f : B) : ℝ :=
  evaluate p.centroid u g (m.owner f) (p.boundary f)

theorem evaluate_zero (x : C → Vector 2) (u : C → ℝ) (g : C → Vector 2)
    (i : C) (p : Vector 2) (hg : g i = 0) : evaluate x u g i p = u i := by
  simp [evaluate, hg, dot]

theorem interiorTraces_zero (p : Points C I B) (m : Assembly.Interfaces C I B)
    (u : C → ℝ) (g : C → Vector 2) (f : I) (hl : g (m.tail f) = 0) (hr : g (m.head f) = 0) :
    interiorTraces p m u g f = (u (m.tail f), u (m.head f)) := by
  simp [interiorTraces, evaluate_zero, hl, hr]

theorem boundaryTrace_zero (p : Points C I B) (m : Assembly.Interfaces C I B)
    (u : C → ℝ) (g : C → Vector 2) (f : B) (hg : g (m.owner f) = 0) :
    boundaryTrace p m u g f = u (m.owner f) :=
  evaluate_zero _ _ _ _ _ hg

theorem gradient_constant (x : C → Vector 2) (k : ℝ) (i : C) (s : C × C)
    (h : ValidStencil x i s) : gradient x (fun _ => k) i s h = 0 := by
  funext j
  fin_cases j <;> simp [gradient]

theorem constant_traces (p : Points C I B) (m : Assembly.Interfaces C I B) (k : ℝ)
    (s : C → C × C) (h : ∀ i, ValidStencil p.centroid i (s i)) :
    let g := fun i => gradient p.centroid (fun _ => k) i (s i) (h i)
    (∀ f, interiorTraces p m (fun _ => k) g f = (k, k)) ∧
      (∀ f, boundaryTrace p m (fun _ => k) g f = k) := by
  dsimp only
  exact ⟨fun f => interiorTraces_zero _ _ _ _ f (gradient_constant ..) (gradient_constant ..),
    fun f => boundaryTrace_zero _ _ _ _ f (gradient_constant ..)⟩

theorem gradient_affine (x : C → Vector 2) (a : ℝ) (β : Vector 2) (i : C) (s : C × C)
    (h : ValidStencil x i s) : gradient x (fun j => a + dot β (x j)) i s h = β := by
  have hdet : determinant x i s ≠ 0 := h
  funext j
  fin_cases j <;>
    simp [gradient, dot, Fin.sum_univ_two, Pi.sub_apply] <;>
    apply (div_eq_iff hdet).2 <;> simp only [determinant, Pi.sub_apply] <;> ring

theorem evaluate_affine (x : C → Vector 2) (a : ℝ) (β : Vector 2)
    (g : C → Vector 2) (i : C) (p : Vector 2) (hg : g i = β) :
    evaluate x (fun j => a + dot β (x j)) g i p = a + dot β p := by
  simp only [evaluate, hg, dot, Fin.sum_univ_two, Pi.sub_apply]
  ring

/-- Affine reproduction on one interior face needs only the two endpoint stencils. -/
theorem affine_interiorTrace (p : Points C I B) (m : Assembly.Interfaces C I B)
    (a : ℝ) (β : Vector 2) (s : C → C × C) (g : C → Vector 2) (f : I)
    (ht : ValidStencil p.centroid (m.tail f) (s (m.tail f)))
    (hh : ValidStencil p.centroid (m.head f) (s (m.head f))) :
    let u := fun i => a + dot β (p.centroid i)
    g (m.tail f) = gradient p.centroid u (m.tail f) (s (m.tail f)) ht →
    g (m.head f) = gradient p.centroid u (m.head f) (s (m.head f)) hh →
    interiorTraces p m u g f = (a + dot β (p.interior f), a + dot β (p.interior f)) := by
  dsimp only
  intro hgt hgh
  exact Prod.ext
    (evaluate_affine _ a β g _ _ (hgt.trans (gradient_affine _ a β _ _ ht)))
    (evaluate_affine _ a β g _ _ (hgh.trans (gradient_affine _ a β _ _ hh)))

/-- Affine reproduction at a boundary face needs only the owner's stencil. -/
theorem affine_boundaryTrace (p : Points C I B) (m : Assembly.Interfaces C I B)
    (a : ℝ) (β : Vector 2) (s : C → C × C) (g : C → Vector 2) (f : B)
    (ho : ValidStencil p.centroid (m.owner f) (s (m.owner f))) :
    let u := fun i => a + dot β (p.centroid i)
    g (m.owner f) = gradient p.centroid u (m.owner f) (s (m.owner f)) ho →
    boundaryTrace p m u g f = a + dot β (p.boundary f) := by
  dsimp only
  intro hgo
  exact evaluate_affine _ a β g _ _ (hgo.trans (gradient_affine _ a β _ _ ho))

theorem affine_traces (p : Points C I B) (m : Assembly.Interfaces C I B) (a : ℝ) (β : Vector 2)
    (s : C → C × C) (h : ∀ i, ValidStencil p.centroid i (s i)) :
    let u := fun i => a + dot β (p.centroid i)
    let g := fun i => gradient p.centroid u i (s i) (h i)
    (∀ f, interiorTraces p m u g f = (a + dot β (p.interior f), a + dot β (p.interior f))) ∧
      (∀ f, boundaryTrace p m u g f = a + dot β (p.boundary f)) := by
  dsimp only
  exact ⟨fun f => affine_interiorTrace p m a β s _ f (h (m.tail f)) (h (m.head f)) rfl rfl,
    fun f => affine_boundaryTrace p m a β s _ f (h (m.owner f)) rfl⟩

theorem trace_ownership (p : Points C I B) (m : Assembly.Interfaces C I B)
    (u : C → ℝ) (g : C → Vector 2) :
    (∀ f, (interiorTraces p m u g f).1 = evaluate p.centroid u g (m.tail f) (p.interior f)) ∧
    (∀ f, (interiorTraces p m u g f).2 = evaluate p.centroid u g (m.head f) (p.interior f)) ∧
    (∀ f, boundaryTrace p m u g f = evaluate p.centroid u g (m.owner f) (p.boundary f)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem interiorTraces_reverse (p : Points C I B) (G : Geometry 2 C I B)
    (rev : I → Prop) [DecidablePred rev] (u : C → ℝ) (g : C → Vector 2) (f : I) (hf : rev f) :
    let reversed := { G with interfaces := G.interfaces.reverse rev,
                             interiorArea := fun j => if rev j then -G.interiorArea j else G.interiorArea j }
    interiorTraces p reversed.interfaces u g f = (interiorTraces p G.interfaces u g f).swap := by
  simp [interiorTraces, Assembly.Interfaces.reverse, hf, Prod.swap]

/-- Relabel point data by inverse lookup. The physical points do not change. -/
def Points.reindex (p : Points C I B) (c : C ≃ C') (e : I ≃ I') (b : B ≃ B') : Points C' I' B' :=
  ⟨p.centroid ∘ c.symm, p.interior ∘ e.symm, p.boundary ∘ b.symm⟩

/-- Carry the ordered samples forward, after looking up the old cell. -/
def reindexStencil (s : C → C × C) (c : C ≃ C') (j : C') : C' × C' :=
  (c (s (c.symm j)).1, c (s (c.symm j)).2)

/-- Both rows of the displacement system retain the same vector and scalar difference. -/
theorem stencil_data_reindex (x : C → Vector 2) (u : C → ℝ) (s : C → C × C) (c : C ≃ C') (i : C) :
    let x' := x ∘ c.symm
    let u' := u ∘ c.symm
    let samples := reindexStencil s c (c i)
    (x' samples.1 - x' (c i), u' samples.1 - u' (c i)) =
      (x (s i).1 - x i, u (s i).1 - u i) ∧
    (x' samples.2 - x' (c i), u' samples.2 - u' (c i)) =
      (x (s i).2 - x i, u (s i).2 - u i) := by
  simp [reindexStencil]

theorem determinant_reindex (x : C → Vector 2) (s : C → C × C) (c : C ≃ C') (i : C) :
    determinant (x ∘ c.symm) (c i) (reindexStencil s c (c i)) = determinant x i (s i) := by
  simp [determinant, reindexStencil]

theorem validStencil_reindex (x : C → Vector 2) (s : C → C × C) (c : C ≃ C') (i : C) :
    ValidStencil (x ∘ c.symm) (c i) (reindexStencil s c (c i)) ↔ ValidStencil x i (s i) := by
  simp only [ValidStencil, determinant_reindex]

theorem gradient_reindex (x : C → Vector 2) (u : C → ℝ) (s : C → C × C)
    (c : C ≃ C') (i : C) (h : ValidStencil x i (s i)) :
    gradient (x ∘ c.symm) (u ∘ c.symm) (c i) (reindexStencil s c (c i))
        ((validStencil_reindex x s c i).mpr h) = gradient x u i (s i) h := by
  simp [gradient, reindexStencil, determinant]

theorem evaluate_reindex (x : C → Vector 2) (u : C → ℝ) (g : C → Vector 2)
    (c : C ≃ C') (i : C) (p : Vector 2) :
    evaluate (x ∘ c.symm) (u ∘ c.symm) (g ∘ c.symm) (c i) p = evaluate x u g i p := by
  simp [evaluate]

theorem interiorTraces_reindex (p : Points C I B) (G : Geometry 2 C I B)
    (u : C → ℝ) (g : C → Vector 2) (c : C ≃ C') (e : I ≃ I') (b : B ≃ B') (f : I) :
    interiorTraces (p.reindex c e b) (G.reindex c e b).interfaces (u ∘ c.symm) (g ∘ c.symm) (e f) =
      interiorTraces p G.interfaces u g f := by
  simp [interiorTraces, Points.reindex, Geometry.reindex, Assembly.Interfaces.reindex, evaluate_reindex]

theorem boundaryTrace_reindex (p : Points C I B) (G : Geometry 2 C I B)
    (u : C → ℝ) (g : C → Vector 2) (c : C ≃ C') (e : I ≃ I') (b : B ≃ B') (f : B) :
    boundaryTrace (p.reindex c e b) (G.reindex c e b).interfaces (u ∘ c.symm) (g ∘ c.symm) (b f) =
      boundaryTrace p G.interfaces u g f := by
  simp [boundaryTrace, Points.reindex, Geometry.reindex, Assembly.Interfaces.reindex, evaluate_reindex]

end CFDLean.FixedMesh.Reconstruction
