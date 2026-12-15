import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianSelection
import CFDLean.Exec.FV.Contracts.Multidimensional.BurgersSpatial

/-! The cell-wide MUSCL fallback with related interval and exact-real owner incidences. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.E1.Interval
open Mesh2D (Values Area)
open CartesianEuler (State)
open scoped CFDLean.Exec.E1.Interval

variable {α : Type} {p n : Nat}

def eulerCartesianRawTrace [Scalar α] [ScalarSign α]
    (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (t : Indexed2D.Topology α (n * n) (2 * (n * n)) 0)
    (u : Values (State α) (n * n)) (c : Fin (n * n)) (i : Indexed2D.Incidence (2 * (n * n)) 0) : State α :=
  Vector.ofFn fun k => Reconstruction2D.directional grid t .vanLeer (fun j => (u.get j).get k) c i

def eulerCartesianRawCell [Scalar α] [ScalarSign α]
    (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (t : Indexed2D.Topology α (n * n) (2 * (n * n)) 0)
    (u : Values (State α) (n * n)) (c : Fin (n * n)) : Array (State α) :=
  ((Indexed2D.mesh grid t).incidences c).map (eulerCartesianRawTrace grid t u c)

theorem eulerCartesian_musclTrace_eq_cell [Scalar α] [ScalarSign α] [∀ k, OfNat α k]
    (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (t : Indexed2D.Topology α (n * n) (2 * (n * n)) 0)
    (seam : Mesh2D.Periodic.SeamData α n) (m : Model α (Area α) (State α))
    (noMap : m.variableMap = none) (u : Values (State α) (n * n)) (i : Indexed2D.Incidence (2 * (n * n)) 0) :
    let c := Indexed2D.incidentCell grid i
    CartesianEuler.withTraces grid t m (some (Reconstruction2D.directional grid t .vanLeer))
      (Reconstruction2D.stencilCells seam) u (fun read => read i) =
      if (eulerCartesianRawCell grid t u c).all m.testAdmissible then eulerCartesianRawTrace grid t u c i else u.get c := by
  dsimp only [CartesianEuler.withTraces, LiftedTraces.use]
  let mesh := Indexed2D.mesh grid t
  let c := mesh.incidentCell i
  let rows := mesh.incidences c
  let slot := (Indexed2D.incidenceIndex grid t).slot i
  change lift (m := mesh) m (CartesianEuler.components α) (Reconstruction2D.directional grid t .vanLeer)
    (Reconstruction2D.stencilCells seam) (Indexed2D.cellIndex grid t) (Indexed2D.incidenceIndex grid t) u.get i = _
  rw [lift_apply]
  unfold Internal.cellTraces Internal.cellTracesWithComponents
  rw [noMap]
  let raw := Vector.ofFn fun j : Fin rows.size => eulerCartesianRawTrace grid t u c rows[j]
  change (if raw.toArray.all m.testAdmissible then raw else Vector.replicate _ (u.get c)).get slot = _
  have candidates : raw.toArray = eulerCartesianRawCell grid t u c := by
    apply Array.ext
    · simp only [raw, Vector.size_toArray, eulerCartesianRawCell, Array.size_map]
      rfl
    intro j h₁ h₂
    simp only [raw, eulerCartesianRawCell, Vector.getElem_toArray, Vector.getElem_ofFn, Array.getElem_map, rows]
    rfl
  rw [candidates]
  have atSlot : rows[slot] = i := (Indexed2D.incidenceIndex grid t).incidence_at_slot i
  split
  · rw [ofFn_get, atSlot]
  · change (Vector.replicate _ (u.get c))[slot.val] = _
    rw [Vector.getElem_replicate]

variable {left : Mesh2D.Mesh (Eval p) (n * n) (2 * (n * n)) 0}
variable {right : Mesh2D.Mesh ℝ (n * n) (2 * (n * n)) 0}
variable (lt : Indexed2D.Topology (Eval p) (n * n) (2 * (n * n)) 0)
variable (rt : Indexed2D.Topology ℝ (n * n) (2 * (n * n)) 0)

def auditEulerCartesianSlope (u : Values (State (Eval p)) (n * n))
    (c : Fin (n * n)) (f : Fin (2 * (n * n))) (k : Fin 4) : Except Failure Unit :=
  auditSign (eulerCartesianSlopeProduct u c f k)

theorem eulerCartesianRawTrace_related
    {u : Values (State (Eval p)) (n * n)} {v : Values (State ℝ) (n * n)}
    (states : RelatedValues EulerCartesianFits u v) (c : Fin (n * n))
    (i : Indexed2D.Incidence (2 * (n * n)) 0)
    (audited : ∀ (f : Fin (2 * (n * n))) (k : Fin 4), auditEulerCartesianSlope u c f k = .ok ()) :
    EulerCartesianFits (eulerCartesianRawTrace left lt u c i) (eulerCartesianRawTrace right rt v c i) := by
  intro k
  change Eval.Fits ((Vector.ofFn _).get k) ((Vector.ofFn _).get k)
  rw [ofFn_get, ofFn_get]
  cases i with
  | inl pair =>
    obtain ⟨f, side⟩ := pair
    exact directional_vanLeer_fits lt rt (fun o => states o k) c f side (audited f k)
  | inr tag => exact tag.elim0

private theorem correspondingIncidentCell (geometry : GeometryRelation Eval.Fits left right)
    (i : Indexed2D.Incidence (2 * (n * n)) 0) : Indexed2D.incidentCell left i = Indexed2D.incidentCell right i := by
  cases i with
  | inl pair =>
    obtain ⟨f, side⟩ := pair
    cases side
    · exact geometry.owner f
    · exact geometry.neighbor f
  | inr tag => exact tag.elim0

theorem eulerCartesianRawCell_related (geometry : GeometryRelation Eval.Fits left right)
    {u : Values (State (Eval p)) (n * n)} {v : Values (State ℝ) (n * n)}
    (states : RelatedValues EulerCartesianFits u v) (c : Fin (n * n))
    (audited : ∀ f k, auditEulerCartesianSlope u c f k = .ok ()) :
    ArrayRel EulerCartesianFits (eulerCartesianRawCell left lt u c) (eulerCartesianRawCell right rt v c) := by
  have rows := Indexed2D.incidences_eq_of_incidentCell left right lt rt (correspondingIncidentCell geometry) c
  refine ⟨?_, ?_⟩
  · simp only [eulerCartesianRawCell, Array.size_map]
    exact congrArg Array.size rows
  · intro j hj hk
    unfold eulerCartesianRawCell at hj hk ⊢
    simp only [Array.getElem_map]
    rw [← getElem_congr_coll rows]
    exact eulerCartesianRawTrace_related lt rt states c _ audited

theorem eulerCartesianMusclTrace_related (geometry : GeometryRelation Eval.Fits left right)
    (ls : Mesh2D.Periodic.SeamData (Eval p) n) (rs : Mesh2D.Periodic.SeamData ℝ n)
    {gamma : Eval p} {g : ℝ} (hg : gamma.Fits g)
    {u : Values (State (Eval p)) (n * n)} {v : Values (State ℝ) (n * n)}
    (held : RelatedValues EulerCartesianFits u v)
    (limiterAudit : ∀ c f k, auditEulerCartesianSlope u c f k = .ok ())
    (ownerAudit : ∀ c, ∃ b, auditEulerCartesianChoices gamma (eulerCartesianRawCell left lt u c) = .ok b)
    (i : Indexed2D.Incidence (2 * (n * n)) 0) :
    EulerCartesianFits
      (CartesianEuler.withTraces left lt (intervalEulerCartesianModel gamma)
        (some (Reconstruction2D.directional left lt .vanLeer)) (Reconstruction2D.stencilCells ls) u (fun read => read i))
      (CartesianEuler.withTraces right rt (realEulerCartesianModel g)
        (some (Reconstruction2D.directional right rt .vanLeer)) (Reconstruction2D.stencilCells rs) v (fun read => read i)) := by
  rw [eulerCartesian_musclTrace_eq_cell _ _ ls _ rfl, eulerCartesian_musclTrace_eq_cell _ _ rs _ rfl]
  rw [← correspondingIncidentCell geometry i]
  let c := Indexed2D.incidentCell left i
  obtain ⟨b, checked⟩ := ownerAudit c
  have choices := auditEulerCartesianChoices_sound hg
    (eulerCartesianRawCell_related lt rt geometry held c (limiterAudit c)) checked
  change EulerCartesianFits (if _ then eulerCartesianRawTrace left lt u c i else u.get c)
    (if _ then eulerCartesianRawTrace right rt v c i else v.get c)
  change EulerCartesianFits
    (if (eulerCartesianRawCell left lt u c).all (intervalEulerCartesianValid gamma) then _ else _)
    (if (eulerCartesianRawCell right rt v c).all (realEulerCartesianValid g) then _ else _)
  rw [choices.1, choices.2]
  cases b
  · exact held c
  · exact eulerCartesianRawTrace_related lt rt held c i (limiterAudit c)

end CFDLean.Exec.FV.Contracts.Multidimensional
