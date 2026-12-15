import CFDLean.Exec.FV.Contracts.Multidimensional.WenoRelation

/-! Relate the shared face pipeline, including the selected side and the quadrature fold. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.E1.Interval
open Mesh2D (Values Area)

variable {α β X Y : Type} {p n : Nat}

/-- The interval and reference paths use the same order of conserved components. -/
structure ComponentsRelated {α β X Y : Type} (scalar : α → β → Prop) (rel : X → Y → Prop)
    (left : Components α X) (right : Components β Y) : Prop where
  count : left.count = right.count
  unpack : ∀ {x y}, rel x y → ∀ k, scalar (left.unpack x k) (right.unpack y (Fin.cast count k))
  pack : ∀ x y, (∀ k, scalar (x k) (y (Fin.cast count k))) → rel (left.pack x) (right.pack y)

theorem scalarComponents_related {scalar : α → β → Prop} :
    ComponentsRelated scalar scalar (scalarComponents α) (scalarComponents β) :=
  ⟨rfl, fun h _ => h, fun _ _ h => h ⟨0, Nat.zero_lt_one⟩⟩

abbrev RuleRelated (sample : CartesianWeno.Quadrature (Eval p)) (reference : CartesianWeno.Quadrature ℝ) :=
  RelatedValues (fun x y => x.1.Fits y.1 ∧ x.2.Fits y.2) sample reference

variable {rel : X → Y → Prop}
variable {left : Mesh2D.Mesh (Eval p) (n * n) (2 * (n * n)) 0}
variable {right : Mesh2D.Mesh ℝ (n * n) (2 * (n * n)) 0}
variable {lc : Components (Eval p) X} {rc : Components ℝ Y} {e : Eval p} {epsilon : ℝ}

private theorem ofFn_get {V : Type} {d : Nat} (f : Fin d → V) (k : Fin d) :
    (Vector.ofFn f).get k = f k := by
  change (Vector.ofFn f)[k.val] = f k
  rw [Vector.getElem_ofFn]

theorem normalTraces_related (components : ComponentsRelated Eval.Fits rel lc rc)
    (geometry : GeometryRelation Eval.Fits left right) (he : e.Fits epsilon)
    {u : Values X (n * n)} {v : Values Y (n * n)} (states : RelatedValues rel u v) :
    RelatedValues (fun x y => rel x.1 y.1 ∧ rel x.2 y.2)
      (CartesianWeno.normalTraces left lc e u) (CartesianWeno.normalTraces right rc epsilon v) := by
  intro f
  let index := PeriodicMesh2D.cellIndex n
  let horizontal := ((PeriodicMesh2D.faceIndex n).symm f).1 == 0
  let move (step : Fin n → Fin n) (i : Fin (n * n)) :=
    index (CartesianWeno.shiftCell horizontal step (index.symm i))
  let readLeft (prev next : Fin n → Fin n) (i : Fin (n * n)) :=
    lc.pack (_root_.Vector.ofFn fun k =>
      GradedWeno.edge e ⟨1, 1, 1, 1, 1⟩
        (GradedWeno.gather (move prev) (move next) (fun j => lc.unpack u[j] k) i)).get
  let readRight (prev next : Fin n → Fin n) (i : Fin (n * n)) :=
    rc.pack (_root_.Vector.ofFn fun k =>
      GradedWeno.edge epsilon ⟨1, 1, 1, 1, 1⟩
        (GradedWeno.gather (move prev) (move next) (fun j => rc.unpack v[j] k) i)).get
  have enclosure (prev next : Fin n → Fin n) (i : Fin (n * n)) :
      rel (readLeft prev next i) (readRight prev next i) := by
    unfold readLeft readRight
    apply components.pack
    intro k
    simp only [ofFn_get]
    exact normalEdge_fits he (fun j => components.unpack (states j) k) (move prev) (move next) i
  simp only [CartesianWeno.normalTraces, Fin.getElem_fin, Vector.getElem_ofFn]
  change rel (readLeft prevIdx nextIdx left.interior[f].owner)
    (readRight prevIdx nextIdx right.interior[f].owner) ∧
    rel (readLeft nextIdx prevIdx left.interior[f].neighbor)
      (readRight nextIdx prevIdx right.interior[f].neighbor)
  rw [← geometry.owner f, ← geometry.neighbor f]
  exact ⟨enclosure _ _ _, enclosure _ _ _⟩

theorem sideCandidates_related (components : ComponentsRelated Eval.Fits rel lc rc)
    (he : e.Fits epsilon) {rule : CartesianWeno.Quadrature (Eval p)} {exactRule : CartesianWeno.Quadrature ℝ}
    (quadrature : RuleRelated rule exactRule) {u : Fin (2 * (n * n)) → X} {v : Fin (2 * (n * n)) → Y}
    (states : ∀ i, rel (u i) (v i)) (f : Fin (2 * (n * n))) :
    RelatedValues rel (CartesianWeno.sideCandidates lc e rule u f)
      (CartesianWeno.sideCandidates rc epsilon exactRule v f) := by
  intro q
  simp only [CartesianWeno.sideCandidates, Fin.getElem_fin, Vector.getElem_map]
  apply components.pack
  intro k
  simp only [ofFn_get, Vector.getElem_ofFn]
  exact evaluate_fits (components.unpack (states f) k) (quadrature q).1
    (transverse_fits he
      (gather_related _ _ (fun i => components.unpack (states i) k) f))

theorem sideSamples_related (components : ComponentsRelated Eval.Fits rel lc rc)
    (he : e.Fits epsilon) {rule : CartesianWeno.Quadrature (Eval p)} {exactRule : CartesianWeno.Quadrature ℝ}
    (quadrature : RuleRelated rule exactRule) {u : Fin (2 * (n * n)) → X} {v : Fin (2 * (n * n)) → Y}
    (states : ∀ i, rel (u i) (v i)) (f : Fin (2 * (n * n))) {mean : X} {exactMean : Y}
    (fallback : rel mean exactMean) (valid : X → Bool) (exactValid : Y → Bool)
    (branch : (CartesianWeno.sideCandidates lc e rule u f).toArray.all valid =
      (CartesianWeno.sideCandidates rc epsilon exactRule v f).toArray.all exactValid) :
    RelatedValues rel (CartesianWeno.sideSamples (n := n) lc valid e rule u f mean)
      (CartesianWeno.sideSamples (n := n) rc exactValid epsilon exactRule v f exactMean) := by
  simp only [CartesianWeno.sideSamples, branch]
  split
  · exact sideCandidates_related components he quadrature states f
  · intro j
    simpa only [Fin.getElem_fin, Vector.getElem_replicate] using fallback

/-- Use the same reconstructed endpoints and the same side-admissibility decisions. -/
theorem faceSamples_related (components : ComponentsRelated Eval.Fits rel lc rc)
    (geometry : GeometryRelation Eval.Fits left right) (he : e.Fits epsilon)
    {rule : CartesianWeno.Quadrature (Eval p)} {exactRule : CartesianWeno.Quadrature ℝ}
    (quadrature : RuleRelated rule exactRule) {u : Values X (n * n)} {v : Values Y (n * n)}
    (states : RelatedValues rel u v) (valid : X → Bool) (exactValid : Y → Bool)
    (branch : ∀ (first : Bool) (f : Fin (2 * (n * n))),
      let l := CartesianWeno.normalTraces left lc e u
      let r := CartesianWeno.normalTraces right rc epsilon v
      (CartesianWeno.sideCandidates lc e rule (fun i => if first then l[i].1 else l[i].2) f).toArray.all valid =
      (CartesianWeno.sideCandidates rc epsilon exactRule (fun i => if first then r[i].1 else r[i].2) f).toArray.all exactValid) :
    RelatedValues (fun x y => RelatedValues rel x.1 y.1 ∧ RelatedValues rel x.2 y.2)
      (CartesianWeno.faceSamples left lc valid e rule u) (CartesianWeno.faceSamples right rc exactValid epsilon exactRule v) := by
  intro f
  simp only [CartesianWeno.faceSamples, Fin.getElem_fin, Vector.getElem_ofFn]
  have traces := normalTraces_related components geometry he states
  constructor
  · have mean : rel u[left.interior[f].owner] v[right.interior[f].owner] := by
      change rel (u.get left.interior[f].owner) (v.get right.interior[f].owner)
      rw [← geometry.owner f]
      exact states _
    exact sideSamples_related components he quadrature (fun i => (traces i).1) f mean valid exactValid (branch true f)
  · have mean : rel u[left.interior[f].neighbor] v[right.interior[f].neighbor] := by
      change rel (u.get left.interior[f].neighbor) (v.get right.interior[f].neighbor)
      rw [← geometry.neighbor f]
      exact states _
    exact sideSamples_related components he quadrature (fun i => (traces i).2) f mean valid exactValid (branch false f)

theorem integrate_related {lModel : Model (Eval p) (Area (Eval p)) X} {rModel : Model ℝ (Area ℝ) Y}
    {lFlux : NumericalTransfer (Area (Eval p)) X} {rFlux : NumericalTransfer (Area ℝ) Y}
    {rule : CartesianWeno.Quadrature (Eval p)} {exactRule : CartesianWeno.Quadrature ℝ}
    {a : Area (Eval p)} {b : Area ℝ} {left1 right1 : Values X 3} {left2 right2 : Values Y 3}
    (quadrature : RuleRelated rule exactRule) (xs : RelatedValues rel left1 left2)
    (ys : RelatedValues rel right1 right2)
    (zero : rel lModel.zero rModel.zero)
    (add : ∀ {x y a b}, rel x y → rel a b → rel (lModel.add x a) (rModel.add y b))
    (scale : ∀ {x y w v}, Eval.Fits w v → rel x y → rel (lModel.scale w x) (rModel.scale v y))
    (flux : ∀ {x y u v}, rel x y → rel u v → rel (lFlux a x u) (rFlux b y v)) :
    rel (CartesianWeno.integrate lModel lFlux rule a left1 right1)
      (CartesianWeno.integrate rModel rFlux exactRule b left2 right2) := by
  apply finFoldl_related _ _ _ _ zero
  intro i x y h
  exact add h (scale (quadrature i).2 (flux (xs i) (ys i)))

end CFDLean.Exec.FV.Contracts.Multidimensional
