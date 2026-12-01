import CFDLean.Discrete.FixedMeshReconstruction

/-! Scalar reconstruction with explicitly supplied displacement rows and incident offsets. -/
noncomputable section
namespace CFDLean.FixedMesh.Reconstruction

variable {C I B C' I' B' : Type*}

def det (d e : Vector 2) : ℝ := d 0 * e 1 - d 1 * e 0

def gradientOf (d e : Vector 2) (δd δe : ℝ) (_valid : det d e ≠ 0) : Vector 2 :=
  ![(e 1 * δd - d 1 * δe) / det d e, (d 0 * δe - e 0 * δd) / det d e]

def gradientAt (labels : C → C × C) (disp : C → Vector 2 × Vector 2)
    (u : C → ℝ) (i : C) (h : det (disp i).1 (disp i).2 ≠ 0) : Vector 2 :=
  gradientOf (disp i).1 (disp i).2 (u (labels i).1 - u i) (u (labels i).2 - u i) h

def evaluateAt (u : ℝ) (g o : Vector 2) : ℝ := u + dot g o

def interiorTracesAt (m : Assembly.Interfaces C I B) (u : C → ℝ) (g : C → Vector 2)
    (f : I) (offsets : Vector 2 × Vector 2) : ℝ × ℝ :=
  (evaluateAt (u (m.tail f)) (g (m.tail f)) offsets.1,
   evaluateAt (u (m.head f)) (g (m.head f)) offsets.2)

def boundaryTraceAt (m : Assembly.Interfaces C I B) (u : C → ℝ) (g : C → Vector 2)
    (b : B) (offset : Vector 2) : ℝ :=
  evaluateAt (u (m.owner b)) (g (m.owner b)) offset

theorem determinant_eq_det (x : C → Vector 2) (i : C) (s : C × C) :
    determinant x i s = det (x s.1 - x i) (x s.2 - x i) := rfl

theorem gradient_eq_gradientOf (x : C → Vector 2) (u : C → ℝ) (i : C) (s : C × C)
    (h : ValidStencil x i s) :
    gradient x u i s h =
      gradientOf (x s.1 - x i) (x s.2 - x i) (u s.1 - u i) (u s.2 - u i) h := rfl

theorem evaluate_eq_evaluateAt (x : C → Vector 2) (u : C → ℝ) (g : C → Vector 2)
    (i : C) (p : Vector 2) :
    evaluate x u g i p = evaluateAt (u i) (g i) (p - x i) := rfl

theorem interiorTraces_eq_interiorTracesAt (p : Points C I B) (m : Assembly.Interfaces C I B)
    (u : C → ℝ) (g : C → Vector 2) (f : I) :
    interiorTraces p m u g f = interiorTracesAt m u g f
      (p.interior f - p.centroid (m.tail f), p.interior f - p.centroid (m.head f)) := rfl

theorem boundaryTrace_eq_boundaryTraceAt (p : Points C I B) (m : Assembly.Interfaces C I B)
    (u : C → ℝ) (g : C → Vector 2) (b : B) :
    boundaryTrace p m u g b = boundaryTraceAt m u g b (p.boundary b - p.centroid (m.owner b)) := rfl

theorem evaluateAt_zero (u : ℝ) (o : Vector 2) : evaluateAt u 0 o = u := by
  simp [evaluateAt, dot]

theorem interiorTracesAt_zero (m : Assembly.Interfaces C I B) (u : C → ℝ) (g : C → Vector 2)
    (f : I) (offsets : Vector 2 × Vector 2) (ht : g (m.tail f) = 0) (hh : g (m.head f) = 0) :
    interiorTracesAt m u g f offsets = (u (m.tail f), u (m.head f)) := by
  simp [interiorTracesAt, ht, hh, evaluateAt_zero]

theorem boundaryTraceAt_zero (m : Assembly.Interfaces C I B) (u : C → ℝ) (g : C → Vector 2)
    (b : B) (offset : Vector 2) (h : g (m.owner b) = 0) :
    boundaryTraceAt m u g b offset = u (m.owner b) := by
  simp [boundaryTraceAt, h, evaluateAt_zero]

theorem gradientOf_zero (d e : Vector 2) (h : det d e ≠ 0) : gradientOf d e 0 0 h = 0 := by
  funext a
  fin_cases a <;> simp [gradientOf]

theorem gradientAt_constant (labels : C → C × C) (disp : C → Vector 2 × Vector 2)
    (k : ℝ) (i : C) (h : det (disp i).1 (disp i).2 ≠ 0) :
    gradientAt labels disp (fun _ => k) i h = 0 := by
  simpa [gradientAt] using gradientOf_zero (disp i).1 (disp i).2 h

theorem interiorTracesAt_constant (m : Assembly.Interfaces C I B) (labels : C → C × C)
    (disp : C → Vector 2 × Vector 2) (k : ℝ) (g : C → Vector 2) (f : I)
    (offsets : Vector 2 × Vector 2)
    (ht : det (disp (m.tail f)).1 (disp (m.tail f)).2 ≠ 0)
    (hh : det (disp (m.head f)).1 (disp (m.head f)).2 ≠ 0)
    (gt : g (m.tail f) = gradientAt labels disp (fun _ => k) (m.tail f) ht)
    (gh : g (m.head f) = gradientAt labels disp (fun _ => k) (m.head f) hh) :
    interiorTracesAt m (fun _ => k) g f offsets = (k, k) :=
  interiorTracesAt_zero m _ g f offsets
    (gt.trans (gradientAt_constant ..)) (gh.trans (gradientAt_constant ..))

theorem boundaryTraceAt_constant (m : Assembly.Interfaces C I B) (labels : C → C × C)
    (disp : C → Vector 2 × Vector 2) (k : ℝ) (g : C → Vector 2) (b : B) (offset : Vector 2)
    (h : det (disp (m.owner b)).1 (disp (m.owner b)).2 ≠ 0)
    (hg : g (m.owner b) = gradientAt labels disp (fun _ => k) (m.owner b) h) :
    boundaryTraceAt m (fun _ => k) g b offset = k :=
  boundaryTraceAt_zero m _ g b offset (hg.trans (gradientAt_constant ..))

theorem traceAt_ownership (m : Assembly.Interfaces C I B) (u : C → ℝ) (g : C → Vector 2) :
    (∀ f o, (interiorTracesAt m u g f o).1 = evaluateAt (u (m.tail f)) (g (m.tail f)) o.1) ∧
    (∀ f o, (interiorTracesAt m u g f o).2 = evaluateAt (u (m.head f)) (g (m.head f)) o.2) ∧
    (∀ b o, boundaryTraceAt m u g b o = evaluateAt (u (m.owner b)) (g (m.owner b)) o) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem interiorTracesAt_reverse (G : Geometry 2 C I B) (rev : I → Prop) [DecidablePred rev]
    (u : C → ℝ) (g : C → Vector 2) (f : I) (o : Vector 2 × Vector 2) (hf : rev f) :
    let reversed := { G with interfaces := G.interfaces.reverse rev,
                             interiorArea := fun j => if rev j then -G.interiorArea j else G.interiorArea j }
    interiorTracesAt reversed.interfaces u g f o.swap = (interiorTracesAt G.interfaces u g f o).swap := by
  simp [interiorTracesAt, Assembly.Interfaces.reverse, hf, Prod.swap]

theorem stencilAt_reindex (labels : C → C × C) (disp : C → Vector 2 × Vector 2) (u : C → ℝ)
    (c : C ≃ C') (i : C) :
    let moved := reindexStencil labels c (c i)
    let u' := u ∘ c.symm
    let d' := (disp ∘ c.symm) (c i)
    d' = disp i ∧
      (u' moved.1 - u' (c i), u' moved.2 - u' (c i)) =
        (u (labels i).1 - u i, u (labels i).2 - u i) ∧
      det d'.1 d'.2 = det (disp i).1 (disp i).2 := by
  simp [reindexStencil]

theorem validStencilAt_reindex (disp : C → Vector 2 × Vector 2) (c : C ≃ C') (i : C) :
    det ((disp ∘ c.symm) (c i)).1 ((disp ∘ c.symm) (c i)).2 ≠ 0 ↔
      det (disp i).1 (disp i).2 ≠ 0 := by simp

theorem gradientAt_reindex (labels : C → C × C) (disp : C → Vector 2 × Vector 2) (u : C → ℝ)
    (c : C ≃ C') (i : C) (h : det (disp i).1 (disp i).2 ≠ 0) :
    gradientAt (reindexStencil labels c) (disp ∘ c.symm) (u ∘ c.symm) (c i)
        ((validStencilAt_reindex disp c i).mpr h) = gradientAt labels disp u i h := by
  simp [gradientAt, gradientOf, reindexStencil]

theorem interiorTracesAt_reindex (G : Geometry 2 C I B) (u : C → ℝ) (g : C → Vector 2)
    (offsets : I → Vector 2 × Vector 2) (c : C ≃ C') (e : I ≃ I') (b : B ≃ B') (f : I) :
    interiorTracesAt (G.reindex c e b).interfaces (u ∘ c.symm) (g ∘ c.symm) (e f)
        ((offsets ∘ e.symm) (e f)) = interiorTracesAt G.interfaces u g f (offsets f) := by
  simp [interiorTracesAt, Geometry.reindex, Assembly.Interfaces.reindex]

theorem boundaryTraceAt_reindex (G : Geometry 2 C I B) (u : C → ℝ) (g : C → Vector 2)
    (offsets : B → Vector 2) (c : C ≃ C') (e : I ≃ I') (b : B ≃ B') (f : B) :
    boundaryTraceAt (G.reindex c e b).interfaces (u ∘ c.symm) (g ∘ c.symm) (b f)
        ((offsets ∘ b.symm) (b f)) = boundaryTraceAt G.interfaces u g f (offsets f) := by
  simp [boundaryTraceAt, Geometry.reindex, Assembly.Interfaces.reindex]

end CFDLean.FixedMesh.Reconstruction
