import CFDLean.Exec.E1.DyadicRelation
import CFDLean.Exec.E1.EulerInterval
import CFDLean.Exec.FV.KernelRelation
import CFDLean.Exec.FV.TableauRelation

/-! Dyadic and real instances of the shared scalar FV operators on one topology. -/
namespace CFDLean.Exec.E1.Interval.Qualification

open CFDLean.Exec CFDLean.Exec.FV

/-- Replace only the cell measures and oriented face areas of an existing topology. -/
abbrev geometry {α : Type} (m : Mesh ℚ) (measure : m.Cell → α) (area : m.Face → α) : Mesh α where
  Cell := m.Cell
  Face := m.Face
  Edge := m.Edge
  Node := m.Node
  Incidence := m.Incidence
  Point := m.Point
  Area := α
  BoundaryTag := m.BoundaryTag
  cells := m.cells
  orderedFaces := m.orderedFaces
  nodePosition := m.nodePosition
  cellNodes := m.cellNodes
  faceEdges := m.faceEdges
  measure := measure
  area := area
  incidentCell := m.incidentCell
  incidences := m.incidences
  owner := m.owner
  neighbor := m.neighbor

def cellIndex {α : Type} {m : Mesh ℚ} (measure : m.Cell → α) (area : m.Face → α)
    (indices : CellIndex m) : CellIndex (geometry m measure area) :=
  ⟨indices.slot, indices.cell_at_slot, indices.slot_of_cell⟩

def incidenceIndex {α : Type} {m : Mesh ℚ} (measure : m.Cell → α) (area : m.Face → α)
    (indices : IncidenceIndex m) : IncidenceIndex (geometry m measure area) :=
  ⟨indices.slot, indices.incidence_at_slot⟩

def linearModel (α : Type) [Scalar α] : Model α α α where
  zero := 0
  add := (· + ·)
  sub := (· - ·)
  scale := (· * ·)
  flux := (· * ·)
  speed := fun _ _ _ => 0
  admissible := fun _ => True
  testAdmissible := fun _ => true

def centred {α : Type} [Scalar α] (area left right : α) : α :=
  area * ((left + right) * Scalar.half)

structure View (α : Type) (m : Mesh ℚ) where
  measure : m.Cell → α
  area : m.Face → α
  exterior : m.BoundaryTag → α
  one : α

variable {m : Mesh ℚ} {p : Nat}

abbrev View.mesh {α : Type} (g : View α m) : Mesh α := geometry m g.measure g.area

def traces {α : Type} [Scalar α] (g : View α m) (cells : CellIndex m)
    (incidences : IncidenceIndex m) (u : m.Cell → α) : m.Incidence → α :=
  lift (m := g.mesh) (linearModel α) (scalarComponents α) firstOrder (fun c => #[c])
    (cellIndex g.measure g.area cells) (incidenceIndex g.measure g.area incidences) u

def faceTransfers {α : Type} [Scalar α] (g : View α m) (cells : CellIndex m)
    (incidences : IncidenceIndex m) (u : m.Cell → α) : m.Face → α :=
  transfers (m := g.mesh) (@centred α _) (fun _ _ tag _ => g.exterior tag) () (traces g cells incidences u)

def operator {α : Type} [Scalar α] (g : View α m) (cells : CellIndex m)
    (incidences : IncidenceIndex m) : SemiDiscrete Unit (m.Cell → α) :=
  fvOperator (m := g.mesh) (linearModel α) g.one
    (fvResidual (m := g.mesh) (linearModel α) (cellIndex g.measure g.area cells)
      (traces g cells incidences) (@centred α _) (fun _ _ tag _ => g.exterior tag))

def euler {α : Type} [Scalar α] (g : View α m) (cells : CellIndex m)
    (incidences : IncidenceIndex m) (dt : α) (u : m.Cell → α) : m.Cell → α :=
  advanceFE (operator g cells incidences) (fun _ x c => dt * x c) (fun x y c => x c - y c) () () u

abbrev Related (u : m.Cell → Eval p) (v : m.Cell → ℝ) : Prop := ∀ c, (u c).Fits (v c)

structure RelatedViews (g : View (Eval p) m) (h : View ℝ m) : Prop where
  measures : ∀ c, (g.measure c).Fits (h.measure c)
  positive : ∀ c, 0 < h.measure c
  areas : ∀ f, (g.area f).Fits (h.area f)
  exterior : ∀ tag, (g.exterior tag).Fits (h.exterior tag)
  one : g.one.Fits h.one

theorem scalarCoefficients_fit (p : Nat) :
    (0 : Eval p).Fits (0 : ℝ) ∧ (Scalar.two : Eval p).Fits (Scalar.two : ℝ) ∧
    (Scalar.half : Eval p).Fits (Scalar.half : ℝ) ∧
    (Scalar.third : Eval p).Fits (Scalar.third : ℝ) ∧
    (Scalar.twoThirds : Eval p).Fits (Scalar.twoThirds : ℝ) ∧
    (Scalar.quarter : Eval p).Fits (Scalar.quarter : ℝ) ∧
    (Scalar.threeQuarters : Eval p).Fits (Scalar.threeQuarters : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (Eval.mk (p := p) (round p (0) (0))).Fits (0 : ℝ)
    simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (0)
  · change (Eval.mk (p := p) (round p (2) (2))).Fits (2 : ℝ)
    simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (2)
  · change (Eval.mk (p := p) (round p (1/2) (1/2))).Fits (1/2 : ℝ)
    simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (1/2)
  · change (Eval.mk (p := p) (round p (1/3) (1/3))).Fits (1/3 : ℝ)
    simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (1/3)
  · change (Eval.mk (p := p) (round p (2/3) (2/3))).Fits (2/3 : ℝ)
    simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (2/3)
  · change (Eval.mk (p := p) (round p (1/4) (1/4))).Fits (1/4 : ℝ)
    simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (1/4)
  · change (Eval.mk (p := p) (round p (3/4) (3/4))).Fits (3/4 : ℝ)
    simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (3/4)

theorem traces_related {g : View (Eval p) m} {h : View ℝ m} (cells : CellIndex m)
    (incidences : IncidenceIndex m) {u : m.Cell → Eval p} {v : m.Cell → ℝ} (input : Related u v)
    (i : m.Incidence) : (traces g cells incidences u i).Fits (traces h cells incidences v i) := by
  unfold traces
  apply lift_related (m := g.mesh) (n := h.mesh) (rel := Eval.Fits) (aligned := id)
  intro j
  have left := lift_apply (m := g.mesh) (linearModel (Eval p)) (scalarComponents (Eval p))
    firstOrder (fun c => #[c]) (cellIndex g.measure g.area cells)
    (incidenceIndex g.measure g.area incidences) u j
  have right := lift_apply (m := h.mesh) (linearModel ℝ) (scalarComponents ℝ)
    firstOrder (fun c => #[c]) (cellIndex h.measure h.area cells)
    (incidenceIndex h.measure h.area incidences) v j
  dsimp only [id_eq]
  rw [← left, ← right, lift_scalar _ _ _ _ _ _ _ rfl rfl, lift_scalar _ _ _ _ _ _ _ rfl rfl]
  exact input _

theorem faceTransfers_related {g : View (Eval p) m} {h : View ℝ m} (data : RelatedViews g h)
    (cells : CellIndex m) (incidences : IncidenceIndex m) {u : m.Cell → Eval p} {v : m.Cell → ℝ}
    (input : Related u v) (f : m.Face) :
    (faceTransfers g cells incidences u f).Fits (faceTransfers h cells incidences v f) := by
  unfold faceTransfers
  apply transfers_related (m := g.mesh) (n := h.mesh) (rel := Eval.Fits) (alignIncidence := id) (alignBoundary := id)
  · rfl
  · cases m.neighbor f <;> rfl
  · exact traces_related cells incidences input
  · intro tag _ _ _
    exact data.exterior tag
  · intro _ _ _ _ left right
    exact Eval.fitsMul (data.areas f) (Eval.fitsMul (Eval.fitsAdd left right)
      (scalarCoefficients_fit p).2.2.1)

private abbrev SlotRelation (xs : Vector (Eval p) m.cells.size) (ys : Vector ℝ m.cells.size) :=
  ∀ j : Fin m.cells.size, xs[j].Fits ys[j]

private theorem set_related {xs : Vector (Eval p) m.cells.size} {ys : Vector ℝ m.cells.size}
    {x : Eval p} {y : ℝ} (j : Fin m.cells.size) (old : SlotRelation xs ys) (value : x.Fits y) :
    SlotRelation (xs.set j.val x) (ys.set j.val y) := by
  intro i
  by_cases same : i.val = j.val
  · simpa [Vector.getElem_set, same] using value
  · simpa [Vector.getElem_set, same, Ne.symm same] using old i

theorem residual_related {g : View (Eval p) m} {h : View ℝ m} (data : RelatedViews g h)
    (cells : CellIndex m) (incidences : IncidenceIndex m) {u : m.Cell → Eval p} {v : m.Cell → ℝ}
    (input : Related u v) : Related ((operator g cells incidences).residual () u)
      ((operator h cells incidences).residual () v) := by
  have related := faceTransfers_related data cells incidences input
  have slots := scatterSlots_related (m := g.mesh) (n := h.mesh)
    (linearModel (Eval p)) (linearModel ℝ) (cellIndex g.measure g.area cells)
    (cellIndex h.measure h.area cells) (faceTransfers g cells incidences u)
    (faceTransfers h cells incidences v) SlotRelation id (by change m.orderedFaces.toList = m.orderedFaces.toList.map id; simp) (by
      intro i
      simpa [linearModel, Vector.getElem_replicate] using (scalarCoefficients_fit p).1) (by
      intro xs ys f old
      let owner := cells.slot (m.incidentCell (m.owner f))
      have added := set_related owner old (Eval.fitsAdd (old owner) (related f))
      simp only [Internal.addFace, Internal.updateIncidentCells, id_eq]
      cases side : m.neighbor f with
      | inr tag =>
        simpa [View.mesh, geometry, side, linearModel, cellIndex, owner] using added
      | inl i =>
        let neighbor := cells.slot (m.incidentCell i)
        simpa [View.mesh, geometry, side, linearModel, cellIndex, owner, neighbor] using
          set_related neighbor added (Eval.fitsSub (added neighbor) (related f)))
  intro c
  exact slots (cells.slot c)

theorem mass_related {g : View (Eval p) m} {h : View ℝ m} (data : RelatedViews g h)
    (cells : CellIndex m) (incidences : IncidenceIndex m) {u : m.Cell → Eval p} {v : m.Cell → ℝ}
    (amount : Related u v) : Related ((operator g cells incidences).solveMass () u)
      ((operator h cells incidences).solveMass () v) := by
  intro c
  unfold operator
  exact volume_related (m := g.mesh) (n := h.mesh) (rel := Eval.Fits) (linearModel (Eval p)) (linearModel ℝ)
    g.one h.one _ _ () () u v c c
    (fun _ _ related => Eval.fitsMul (Eval.fitsDiv data.one (data.measures c)) related) (amount c)

theorem euler_related {g : View (Eval p) m} {h : View ℝ m} (data : RelatedViews g h)
    (cells : CellIndex m) (incidences : IncidenceIndex m) {dt : Eval p} {step : ℝ}
    (time : dt.Fits step) {u : m.Cell → Eval p} {v : m.Cell → ℝ} (input : Related u v) :
    Related (euler g cells incidences dt u) (euler h cells incidences step v) := by
  unfold euler
  exact advanceFE_related (rel := Related) _ _ _ _ _ _ () () () () u v
    (residual_related data cells incidences input)
    (fun _ _ related => mass_related data cells incidences related)
    (fun _ _ related c => Eval.fitsMul time (related c))
    (fun _ _ related c => Eval.fitsSub (input c) (related c))

def fieldValues {α : Type} (m : Mesh ℚ) (u : m.Cell → α) : Array α := m.cells.map u

def checkedField (m : Mesh ℚ) (u : m.Cell → Eval p) : Except Failure (m.Cell → Eval p) :=
  (collect (fieldValues m u)).map fun _ => u

theorem checkedField_encloses (cells : CellIndex m) {u out : m.Cell → Eval p} {v : m.Cell → ℝ}
    (input : Related u v) (ok : checkedField m u = .ok out) :
    ∀ c, ∃ d, (out c).result = .ok d ∧ d.Contains (v c) := by
  unfold checkedField at ok
  cases h : collect (fieldValues m u) with
  | error reason => simp [h, Except.map] at ok
  | ok bounds =>
    simp [h, Except.map] at ok
    subst out
    intro c
    have rel := mapM_sound (f := Eval.result) h
    let j := cells.slot c
    have hj : j.val < (fieldValues m u).size := by simp [fieldValues, j.isLt]
    have hk : j.val < bounds.size := rel.size_eq ▸ hj
    have result := rel.cell j.val hj hk
    have result' : (u c).result = .ok bounds[j.val] := by
      have hi := cells.cell_at_slot c
      change m.cells[j.val] = c at hi
      simp only [fieldValues, Array.getElem_map] at result
      rwa [hi] at result
    exact ⟨_, result', by simpa [Eval.Fits, result', Encloses] using input c⟩

def ensurePositive (g : View (Eval p) m) : Except Failure Unit :=
  m.cells.forM fun c => do
    let box ← (g.measure c).result
    if box.lo ≤ 0 then throw .undefinedDivision

def checkedEuler (g : View (Eval p) m) (cells : CellIndex m) (incidences : IncidenceIndex m)
    (dt : Eval p) (u : m.Cell → Eval p) : Except Failure (m.Cell → Eval p) := do
  ensurePositive g
  checkedField m (euler g cells incidences dt u)

def blend {α : Type} [Scalar α] (a : α) (x : m.Cell → α) (b : α) (y : m.Cell → α) :
    m.Cell → α := fun c => a * x c + b * y c

theorem checkedEuler_related {g : View (Eval p) m} {h : View ℝ m} (data : RelatedViews g h)
    (cells : CellIndex m) (incidences : IncidenceIndex m) {dt : Eval p} {step : ℝ}
    (time : dt.Fits step) {u z : m.Cell → Eval p} {v : m.Cell → ℝ} (input : Related u v)
    (ok : checkedEuler g cells incidences dt u = .ok z) :
    Related z (euler h cells incidences step v) := by
  unfold checkedEuler at ok
  cases positive : ensurePositive g with
  | error err => simp [positive, bind, Except.bind] at ok
  | ok _ =>
    have accepted : checkedField m (euler g cells incidences dt u) = .ok z := by
      simpa [positive, bind, Except.bind] using ok
    intro c
    obtain ⟨d, result, bound⟩ := checkedField_encloses cells
      (euler_related data cells incidences time input) accepted c
    simpa [Eval.Fits, result, Encloses] using bound

theorem checkedBlend_related (cells : CellIndex m) {a b : Eval p} {c d : ℝ}
    (left : a.Fits c) (right : b.Fits d)
    {xs ys z : m.Cell → Eval p} {us vs : m.Cell → ℝ} (x : Related xs us) (y : Related ys vs)
    (ok : checkedField m (blend a xs b ys) = .ok z) : Related z (blend c us d vs) := by
  intro i
  have relation : Related (blend a xs b ys) (blend c us d vs) :=
    fun j => Eval.fitsAdd (Eval.fitsMul left (x j)) (Eval.fitsMul right (y j))
  obtain ⟨box, result, bound⟩ := checkedField_encloses cells relation ok i
  simpa [Eval.Fits, result, Encloses] using bound

def schedule {α : Type} [Scalar α] (method : Method) (one : α) : ShuOsherTableau α :=
  match method with
  | .forwardEuler => feTableau
  | .ssprk3 => ssprk3Tableau one

def intervalSlots (method : Method) (g : View (Eval p) m) (cells : CellIndex m)
    (incidences : IncidenceIndex m) (dt : Eval p) (u : m.Cell → Eval p) :=
  let tab := schedule method g.one
  runTableau.evaluate (M := Except Failure) (T := Unit) tab (fun _ _ _ => ())
    (fun _ _ _ => checkedEuler g cells incidences dt)
    (fun _ a left b right => checkedField m (blend a left b right)) () () u tab.count (by rfl)

noncomputable def realSlots (method : Method) (g : View ℝ m) (cells : CellIndex m)
    (incidences : IncidenceIndex m) (dt : ℝ) (u : m.Cell → ℝ) :=
  let tab := schedule method g.one
  Id.run (runTableau.evaluate (M := Id) (T := Unit) tab (fun _ _ _ => ())
    (fun _ _ _ => euler g cells incidences dt) (fun _ => blend) () () u tab.count (by rfl))

theorem slots_related (method : Method) {g : View (Eval p) m} {h : View ℝ m}
    (data : RelatedViews g h) (cells : CellIndex m) (incidences : IncidenceIndex m)
    {dt : Eval p} {step : ℝ} (time : dt.Fits step)
    {u : m.Cell → Eval p} {v : m.Cell → ℝ} (input : Related u v)
    {out : Vector (m.Cell → Eval p) ((schedule method g.one).count + 1)}
    (ok : intervalSlots method g cells incidences dt u = .ok out)
    (i : Fin ((schedule method g.one).count + 1)) :
    Related out[i] ((realSlots method h cells incidences step v).get
      (Fin.cast (by cases method <;> rfl) i)) := by
  rcases scalarCoefficients_fit p with ⟨_, _, _, third, twoThirds, quarter, threeQuarters⟩
  cases method
  · exact evaluateTableau_except_related (α := Eval p) (β := ℝ) (T := Unit) (U := Unit)
      feTableau feTableau (fun _ _ _ => ()) (fun _ _ _ => ())
      (fun _ _ _ => checkedEuler g cells incidences dt) (fun _ _ _ => euler h cells incidences step)
      (fun _ a left b right => checkedField m (blend a left b right)) (fun _ => blend)
      () () () () u v Related input (by
        intro k hl _ xs ys related
        have zero : k = 0 := by change k < 1 at hl; omega
        subst k
        exact ⟨rfl, fun _ => checkedEuler_related data cells incidences time (related 0)⟩)
      1 (Nat.le_refl 1) (Nat.le_refl 1) out ok i
  · exact evaluateTableau_except_related (α := Eval p) (β := ℝ) (T := Unit) (U := Unit)
      (ssprk3Tableau g.one) (ssprk3Tableau h.one) (fun _ _ _ => ()) (fun _ _ _ => ())
      (fun _ _ _ => checkedEuler g cells incidences dt) (fun _ _ _ => euler h cells incidences step)
      (fun _ a left b right => checkedField m (blend a left b right)) (fun _ => blend)
      () () () () u v Related input (by
        intro k hl _ xs ys related
        change k < 5 at hl
        have label : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases label with rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, fun _ => checkedEuler_related data cells incidences time (related 0)⟩
        · exact ⟨rfl, fun _ => checkedEuler_related data cells incidences time (related 1)⟩
        · exact ⟨rfl, rfl, fun _ => checkedBlend_related cells threeQuarters quarter (related 0) (related 2)⟩
        · exact ⟨rfl, fun _ => checkedEuler_related data cells incidences time (related 3)⟩
        · exact ⟨rfl, rfl, fun _ => checkedBlend_related cells third twoThirds (related 0) (related 4)⟩)
      5 (Nat.le_refl 5) (Nat.le_refl 5) out ok i

end CFDLean.Exec.E1.Interval.Qualification
