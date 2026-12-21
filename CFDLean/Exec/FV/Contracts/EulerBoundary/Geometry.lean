import CFDLean.Exec.FV.Contracts.IndexedBalance
import Std.Data.HashMap.Lemmas

/-! Oriented polygon incidences for the fixed, sheared Cartesian boundary route. -/

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Mesh2D (Area Values)
open scoped BigOperators

abbrev Point := Area ℚ
abbrev Quad := Fin 4 → Point

structure Edge where
  start : Point
  finish : Point
  deriving DecidableEq

def Edge.reverse (edge : Edge) : Edge := ⟨edge.finish, edge.start⟩

def Edge.outward (edge : Edge) : Area ℚ :=
  (edge.finish.2 - edge.start.2, edge.start.1 - edge.finish.1)

def Edge.midpoint (edge : Edge) : Point :=
  ((edge.start.1 + edge.finish.1) / 2, (edge.start.2 + edge.finish.2) / 2)

def edgeOf (q : Quad) (i : Fin 4) : Edge := ⟨q i, q (i + 1)⟩

def crossTerm (edge : Edge) : ℚ := edge.start.1 * edge.finish.2 - edge.start.2 * edge.finish.1

def quadVolume (q : Quad) : ℚ :=
  (crossTerm (edgeOf q 0) + crossTerm (edgeOf q 1) +
    crossTerm (edgeOf q 2) + crossTerm (edgeOf q 3)) / 2

def IsShearedCell (q : Quad) : Prop :=
  (q 0).1 < (q 1).1 ∧ (q 0).2 = (q 1).2 ∧ (q 1).2 < (q 2).2 ∧
    (q 2).2 = (q 3).2 ∧ (q 2).1 - (q 3).1 = (q 1).1 - (q 0).1
  deriving Decidable

theorem quad_outward_closed (q : Quad) :
    (∑ e : Fin 4, (edgeOf q e).outward.1) = 0 ∧
      (∑ e : Fin 4, (edgeOf q e).outward.2) = 0 := by
  constructor <;> simp [Fin.sum_univ_succ, edgeOf, Edge.outward] <;> ring

inductive GeometryRefusal where
  | invalidCell
  | duplicateIncidence
  | interiorOrientation
  | boundaryOrientation
  | incompleteIncidences
  deriving DecidableEq, Repr

private def pickSide (q : Quad) (a : Area ℚ) : Fin 4 :=
  ((List.finRange 4).find? fun e => (edgeOf q e).outward == a).getD 0

/-- At a copy-owner face the sampling position is supplied by its checked owner edge. -/
def ownerMidpoint (q : Quad) (area : Area ℚ) : Point :=
  (edgeOf q (pickSide q area)).midpoint

open Std

private def countKeys {K : Type} [BEq K] [Hashable K]
    (keys : List K) (initial : HashMap K Nat := ∅) : HashMap K Nat :=
  keys.foldl (fun counts key => counts.insert key (counts.getD key 0 + 1)) initial

private theorem countKeys_sound {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (keys : List K) (target : K) (initial : HashMap K Nat) :
    (countKeys keys initial).getD target 0 = initial.getD target 0 + keys.count target := by
  induction keys generalizing initial with
  | nil => simp [countKeys]
  | cons key keys ih =>
    simp only [countKeys, List.foldl_cons] at ⊢
    rw [show (keys.foldl (fun counts key => counts.insert key (counts.getD key 0 + 1))
        (initial.insert key (initial.getD key 0 + 1))) =
          countKeys keys (initial.insert key (initial.getD key 0 + 1)) from rfl, ih, HashMap.getD_insert,
      List.count_cons]
    by_cases h : key = target
    · simp only [h, beq_self_eq_true, ite_true]
      omega
    · simp [h]

private abbrev PointKey := (Int × Nat) × (Int × Nat)
private abbrev EdgeKey := PointKey × PointKey

private def pointKey (p : Point) : PointKey := ((p.1.num, p.1.den), (p.2.num, p.2.den))

private theorem pointKey_injective : Function.Injective pointKey := by
  intro p q eq
  apply Prod.ext
  · exact Rat.ext (congrArg (fun k : PointKey => k.1.1) eq) (congrArg (fun k : PointKey => k.1.2) eq)
  · exact Rat.ext (congrArg (fun k : PointKey => k.2.1) eq) (congrArg (fun k : PointKey => k.2.2) eq)

private def edgeKey (e : Edge) : EdgeKey := (pointKey e.start, pointKey e.finish)

private theorem edgeKey_injective : Function.Injective edgeKey := by
  rintro ⟨start, finish⟩ ⟨start', finish'⟩ eq
  simp only [edgeKey, Prod.mk.injEq] at eq
  rw [pointKey_injective eq.1, pointKey_injective eq.2]

private def rawMultiplicity (edges : List Edge) (e : Edge) : Nat :=
  edges.countP (fun other => decide (other = e ∨ other = e.reverse))

private def edgeMultiplicity (counts : HashMap EdgeKey Nat) (e : Edge) : Nat :=
  counts.getD (edgeKey e) 0 +
    if e = e.reverse then 0 else counts.getD (edgeKey e.reverse) 0

private theorem edgeMultiplicity_sound (edges : List Edge) (e : Edge) :
    edgeMultiplicity (countKeys (edges.map edgeKey)) e = rawMultiplicity edges e := by
  unfold edgeMultiplicity
  simp only [countKeys_sound, HashMap.getD_empty, Nat.zero_add, List.count_eq_countP, List.countP_map]
  induction edges with
  | nil => simp [rawMultiplicity]
  | cons other edges ih =>
    unfold rawMultiplicity at ih ⊢
    simp only [List.countP_cons, Function.comp_apply, beq_iff_eq,
      edgeKey_injective.eq_iff] at ih ⊢
    by_cases reverse : e = e.reverse
    · simp only [← reverse, or_self, ite_true, Nat.add_zero] at ih ⊢
      rw [ih]
      simp only [decide_eq_true_eq]
    · simp only [reverse, ite_false] at ih ⊢
      by_cases here : other = e
      · simp only [here, reverse, ite_true, ite_false, true_or, decide_true, Nat.add_zero]
        omega
      · simp only [here, ite_false, false_or, decide_eq_true_eq, Nat.add_zero]
        omega

private def cellEdges {n : Nat} (quad : Fin n → Quad) (i : Fin n) : List Edge :=
  (List.finRange 4).map (edgeOf (quad i))

private def uses {n : Nat} (quad : Fin n → Quad) (e : Edge) : Nat :=
  (List.finRange n).foldl (fun count i =>
    count + ((List.finRange 4).filter fun side =>
      let other := edgeOf (quad i) side
      decide (e = other ∨ e.reverse = other)).length) 0

private theorem rawMultiplicity_append (e : Edge) (a b : List Edge) :
    rawMultiplicity (a ++ b) e = rawMultiplicity a e + rawMultiplicity b e :=
  List.countP_append

private theorem rawMultiplicity_cell {n : Nat} (quad : Fin n → Quad) (i : Fin n) (e : Edge) :
    rawMultiplicity (cellEdges quad i) e =
      ((List.finRange 4).filter fun side => decide (e = edgeOf (quad i) side ∨
        e.reverse = edgeOf (quad i) side)).length := by
  simp only [rawMultiplicity, cellEdges, List.countP_map, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro side _
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact or_congr eq_comm eq_comm

private theorem multiplicity_fold {n : Nat} (quad : Fin n → Quad) (e : Edge)
    (indices : List (Fin n)) (count : Nat) :
    indices.foldl (fun total i =>
      total + ((List.finRange 4).filter fun side =>
        decide (e = edgeOf (quad i) side ∨ e.reverse = edgeOf (quad i) side)).length) count =
      count + rawMultiplicity (indices.flatMap (cellEdges quad)) e := by
  induction indices generalizing count with
  | nil => simp [rawMultiplicity]
  | cons cell cells ih =>
    rw [List.foldl_cons, List.flatMap_cons, ih, rawMultiplicity_append, rawMultiplicity_cell, Nat.add_assoc]

/-- Every checked edge can read its global exact multiplicity from one scan. -/
private theorem uses_eq_indexed {n : Nat} (quad : Fin n → Quad) (e : Edge) :
    uses quad e = edgeMultiplicity (countKeys (((List.finRange n).flatMap (cellEdges quad)).map edgeKey)) e := by
  rw [edgeMultiplicity_sound, uses, multiplicity_fold, Nat.zero_add]

private def distinctKeys {K : Type} [BEq K] [Hashable K] (keys : List K)
    (counts : HashMap K Nat := countKeys keys) : Bool :=
  keys.all fun key => counts.getD key 0 == 1

private theorem distinctKeys_iff {K : Type} [BEq K] [LawfulBEq K] [Hashable K] (keys : List K) :
    distinctKeys keys = true ↔ keys.Nodup := by
  simp only [distinctKeys, List.all_eq_true, beq_iff_eq, countKeys_sound, HashMap.getD_empty, Nat.zero_add]
  exact List.nodup_iff_count_of_mem.symm

private theorem distinctKeys_map_iff {I K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (keys : List I) (encode : I → K) (injective : Function.Injective encode) :
    distinctKeys (keys.map encode) = true ↔ keys.Nodup := by
  rw [distinctKeys_iff]
  exact List.nodup_map_iff injective

def incidenceAreaSum {n ni nb : Nat} (mesh : Mesh2D.Mesh ℚ n ni nb) (i : Fin n) : Area ℚ :=
  let interior := fun f : Fin ni => mesh.interior[f]
  let boundary := fun f : Fin nb => mesh.boundary[f]
  let measure := fun component : Area ℚ → ℚ =>
    (∑ f : Fin ni, (if (interior f).owner = i then component (interior f).area else 0) -
      ∑ f : Fin ni, if (interior f).neighbor = i then component (interior f).area else 0) +
      ∑ f : Fin nb, if (boundary f).1 = i then component (boundary f).2 else 0
  (measure Prod.fst, measure Prod.snd)

private theorem readFoldAdd {X : Type} {S : Type} [AddCommMonoid S]
    (read : X → S) (x : X) (k : Nat) (update : X → Fin k → X) (delta : Fin k → S)
    (step : ∀ a i, read (update a i) = read a + delta i) :
    read (Fin.foldl k update x) = read x + ∑ i, delta i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last, step, Fin.sum_univ_castSucc, ← add_assoc]
    congr 1
    exact ih _ _ (fun a i => step a i.castSucc)

private theorem areaScatter_component {n ni nb : Nat} (mesh : Mesh2D.Mesh ℚ n ni nb)
    (component : Point → ℚ) (i : Fin n) :
    let inside := mesh.interior.map fun f => component f.area
    let outside := mesh.boundary.map fun f => component f.2
    (Mesh2D.scatter mesh inside outside)[i] =
      (∑ f : Fin ni, (if mesh.interior[f].owner = i then component mesh.interior[f].area else 0) -
        ∑ f : Fin ni, if mesh.interior[f].neighbor = i then component mesh.interior[f].area else 0) +
        ∑ f : Fin nb, if mesh.boundary[f].1 = i then component mesh.boundary[f].2 else 0 := by
  dsimp only [Mesh2D.scatter]
  let read (x : Mesh2D.Values ℚ n) := x[i]
  let delta (f : Fin ni) :=
    (if mesh.interior[f].owner = i then component mesh.interior[f].area else 0) -
    (if mesh.interior[f].neighbor = i then component mesh.interior[f].area else 0)
  rw [show ∀ x : Mesh2D.Values ℚ n, x[i] = read x from fun _ => rfl]
  rw [readFoldAdd read _ nb _ (fun f => if mesh.boundary[f].1 = i then component mesh.boundary[f].2 else 0)]
  · rw [readFoldAdd read _ ni _ delta]
    · simp [read, delta, Finset.sum_sub_distrib]
    · intro r j
      have distinct := mesh.interior[j].distinct
      by_cases ho : mesh.interior[j].owner = i <;> by_cases hn : mesh.interior[j].neighbor = i <;>
        simp_all [read, delta, Fin.val_inj, sub_eq_add_neg]
  · intro r j
    by_cases h : mesh.boundary[j].1 = i <;> simp_all [read, Fin.val_inj]

variable {n ni nb : Nat}

private def scatterAreaComponent (mesh : Mesh2D.Mesh ℚ n ni nb) (axis : Point → ℚ) : Values ℚ n :=
  Mesh2D.scatter mesh (mesh.interior.map fun f => axis f.area) (mesh.boundary.map fun f => axis f.2)

private theorem checkedAreaClosure (mesh : Mesh2D.Mesh ℚ n ni nb)
    (closed : ∀ i : Fin n, (scatterAreaComponent mesh Prod.fst)[i] = 0 ∧
      (scatterAreaComponent mesh Prod.snd)[i] = 0) :
    ∀ i, incidenceAreaSum mesh i = (0, 0) := fun i =>
  Prod.ext ((areaScatter_component mesh Prod.fst i).symm.trans (closed i).1)
    ((areaScatter_component mesh Prod.snd i).symm.trans (closed i).2)

/-- Validate closure using the ordered incidence scatter, independently of a chart. -/
def checkAreaClosure (mesh : Mesh2D.Mesh ℚ n ni nb) :
    Option (PLift (∀ i, incidenceAreaSum mesh i = (0, 0))) :=
  let x := scatterAreaComponent mesh Prod.fst
  let y := scatterAreaComponent mesh Prod.snd
  if closed : ∀ i : Fin n, x[i] = 0 ∧ y[i] = 0 then some ⟨checkedAreaClosure mesh closed⟩
  else none

structure CheckedGeometry (mesh : Mesh2D.Mesh ℚ n ni nb) (quad : Fin n → Quad)
    (samples : Fin nb → Point) where
  ownerSide : Fin ni → Fin 4
  neighborSide : Fin ni → Fin 4
  outsideSide : Fin nb → Fin 4
  volumes : ∀ i, IsShearedCell (quad i) ∧ 0 < mesh.volume[i] ∧ mesh.volume[i] = quadVolume (quad i)
  interiorEdges : ∀ f : Fin ni,
    let record := mesh.interior[f]
    let edge := edgeOf (quad record.owner) (ownerSide f)
    (0, 0) ≠ record.area ∧ edge.outward = record.area ∧
      (edgeOf (quad record.neighbor) (neighborSide f)) = edge.reverse ∧ uses quad edge = 2
  exteriorEdges : ∀ f : Fin nb,
    let record := mesh.boundary[f]
    let edge := edgeOf (quad record.1) (outsideSide f)
    (0, 0) ≠ record.2 ∧ edge.outward = record.2 ∧ edge.midpoint = samples f ∧ uses quad edge = 1
  closure : ∀ i, incidenceAreaSum mesh i = (0, 0)
  partition : ∀ i : Fin n, ∀ e : Fin 4,
    let interior := (List.finRange ni).flatMap fun f =>
      [(mesh.interior[f].owner, ownerSide f), (mesh.interior[f].neighbor, neighborSide f)]
    let exterior := (List.finRange nb).map fun f => (mesh.boundary[f].1, outsideSide f)
    (interior ++ exterior).count (i, e) = 1

/-- All tests use decoded rational data, including the orientation and the cell measures. -/
def checkGeometry (mesh : Mesh2D.Mesh ℚ n ni nb) (quad : Fin n → Quad)
    (samples : Fin nb → Point) : Except GeometryRefusal (CheckedGeometry mesh quad samples) :=
  let ownerSide : Fin ni → Fin 4 := fun f =>
    let record := mesh.interior[f]
    pickSide (quad record.owner) record.area
  let neighborSide : Fin ni → Fin 4 := fun f =>
    let record := mesh.interior[f]
    pickSide (quad record.neighbor) (-record.area.1, -record.area.2)
  let outsideSide : Fin nb → Fin 4 := fun f =>
    let record := mesh.boundary[f]
    pickSide (quad record.1) record.2
  let exterior := (List.finRange nb).map fun f => mesh.boundary[f]
  let edgeCounts := countKeys (((List.finRange n).flatMap (cellEdges quad)).map edgeKey)
  let inside := (List.finRange ni).flatMap fun f =>
    [(mesh.interior[f].owner, ownerSide f), (mesh.interior[f].neighbor, neighborSide f)]
  let outside := (List.finRange nb).map fun f => (mesh.boundary[f].1, outsideSide f)
  let cover := countKeys (inside ++ outside)
  let component := scatterAreaComponent mesh
  let boundaryKey (f : Fin n × Point) := (f.1, pointKey f.2)
  have keyInjective : Function.Injective boundaryKey := fun _ _ h =>
    Prod.ext (congrArg (fun key : Fin n × PointKey => key.1) h)
      (pointKey_injective (congrArg (fun key : Fin n × PointKey => key.2) h))
  let exteriorNodup := decidable_of_iff (distinctKeys (exterior.map boundaryKey) = true)
    (distinctKeys_map_iff exterior boundaryKey keyInjective)
  let incidenceNodup := decidable_of_iff (distinctKeys (inside ++ outside) cover = true)
    (distinctKeys_iff (inside ++ outside))
  if volumes : ∀ i, IsShearedCell (quad i) ∧ 0 < mesh.volume[i] ∧ mesh.volume[i] = quadVolume (quad i) then
    if !(@decide _ exteriorNodup) then .error .duplicateIncidence
    else if interiorEdges : ∀ f : Fin ni,
      let record := mesh.interior[f]
      let edge := edgeOf (quad record.owner) (ownerSide f)
      (0, 0) ≠ record.area ∧ edge.outward = record.area ∧
        (edgeOf (quad record.neighbor) (neighborSide f)) = edge.reverse ∧ edgeMultiplicity edgeCounts edge = 2 then
      if exteriorEdges : ∀ f : Fin nb,
        let record := mesh.boundary[f]
        let edge := edgeOf (quad record.1) (outsideSide f)
        (0, 0) ≠ record.2 ∧ edge.outward = record.2 ∧ edge.midpoint = samples f ∧ edgeMultiplicity edgeCounts edge = 1 then
        if !(@decide _ incidenceNodup) then .error .duplicateIncidence
        else if partition : ∀ i : Fin n, ∀ e : Fin 4, cover.getD (i, e) 0 = 1 then
          let x := component Prod.fst
          let y := component Prod.snd
          if closed : ∀ i : Fin n, x[i] = 0 ∧ y[i] = 0 then
            .ok ⟨ownerSide, neighborSide, outsideSide, volumes,
              (by simpa only [edgeCounts, ← uses_eq_indexed] using interiorEdges),
              (by simpa only [edgeCounts, ← uses_eq_indexed] using exteriorEdges),
              checkedAreaClosure mesh closed,
              (by simpa only [cover, countKeys_sound, HashMap.getD_empty, Nat.zero_add] using partition)⟩
          else .error .incompleteIncidences
        else .error .incompleteIncidences
      else .error .boundaryOrientation
    else .error .interiorOrientation
  else .error .invalidCell

theorem checkedGeometry_incidentEdges (mesh : Mesh2D.Mesh ℚ n ni nb) (quad : Fin n → Quad)
    (samples : Fin nb → Point) (checked : CheckedGeometry mesh quad samples) (f : Fin nb) :
    let record := mesh.boundary[f]
    let edge := edgeOf (quad record.1) (checked.outsideSide f)
    edge.outward = record.2 ∧ edge.midpoint = samples f :=
  ⟨(checked.exteriorEdges f).2.1, (checked.exteriorEdges f).2.2.1⟩

theorem patchPartition_sound {np : Nat} {S : Type} [AddCommMonoid S]
    (patch : Fin nb → Fin np) (transfer : Fin nb → S) :
    (∑ p : Fin np, ∑ f ∈ Finset.univ.filter (fun f => patch f = p), transfer f) =
      ∑ f : Fin nb, transfer f :=
  Finset.sum_fiberwise Finset.univ patch transfer

abbrev Polygon := Array Point

def polygonEdge (cycle : Polygon) (side : Fin cycle.size) : Edge :=
  ⟨cycle[side], cycle[(side.val + 1) % cycle.size]'(Nat.mod_lt _ (Nat.zero_lt_of_lt side.isLt))⟩

private def polygonEdges (cycle : Polygon) : List Edge :=
  (List.finRange cycle.size).map (polygonEdge cycle)

def polygonVolume (cycle : Polygon) : ℚ :=
  ((polygonEdges cycle).map crossTerm).sum / 2

private def orientation (e : Edge) (p : Point) : ℚ :=
  (e.finish.1 - e.start.1) * (p.2 - e.start.2) -
  (e.finish.2 - e.start.2) * (p.1 - e.start.1)

private def inBounds (e : Edge) (p : Point) : Prop :=
  min e.start.1 e.finish.1 ≤ p.1 ∧ p.1 ≤ max e.start.1 e.finish.1 ∧
  min e.start.2 e.finish.2 ≤ p.2 ∧ p.2 ≤ max e.start.2 e.finish.2

private instance (e : Edge) (p : Point) : Decidable (inBounds e p) := by
  unfold inBounds
  infer_instance

private def onSegment (e : Edge) (p : Point) : Bool :=
  decide (inBounds e p ∧ orientation e p = 0)

private def touchesInside (point : Point) (e : Edge) : Bool :=
  point != e.start && point != e.finish && onSegment e point

private def properCrossing (a b : Edge) : Bool :=
  decide (orientation a b.start * orientation a b.finish < 0 ∧
    orientation b a.start * orientation b a.finish < 0)

private def badIntersection (a b : Edge) : Bool :=
  let intersects (axis : Point → ℚ) :=
    decide (min (axis a.start) (axis a.finish) ≤ max (axis b.start) (axis b.finish) ∧
      min (axis b.start) (axis b.finish) ≤ max (axis a.start) (axis a.finish))
  intersects Prod.fst && intersects Prod.snd &&
    (properCrossing a b || touchesInside a.start b || touchesInside a.finish b ||
      touchesInside b.start a || touchesInside b.finish a)

/-- Adjacent edges may share their cycle vertex. A repeated vertex or
an intersection through the interior of either edge invalidates the cycle. -/
def simplePolygon (cycle : Polygon) : Bool :=
  let edges := polygonEdges cycle
  distinctKeys (cycle.toList.map pointKey) &&
    edges.all (fun a => edges.all (fun b => !badIntersection a b))

private def strictInterior (edges : List Edge) (point : Point) : Bool :=
  !edges.any (fun e => onSegment e point) &&
  edges.foldl (fun odd e =>
    if (e.start.2 > point.2) == (e.finish.2 > point.2) then odd
    else
      let crossing := if e.start.2 < e.finish.2 then 0 < orientation e point else orientation e point < 0
      odd != crossing) false

private def bounds (cycle : Polygon) : Edge :=
  cycle.foldl (fun (box : Edge) p =>
    ⟨(min box.start.1 p.1, min box.start.2 p.2),
      (max box.finish.1 p.1, max box.finish.2 p.2)⟩) ⟨cycle[0]!, cycle[0]!⟩

private def boxesMeet (a b : Edge) : Bool :=
  decide (a.start.1 ≤ b.finish.1 ∧ b.start.1 ≤ a.finish.1 ∧
    a.start.2 ≤ b.finish.2 ∧ b.start.2 ≤ a.finish.2)

private def conformingPolygons (polygons : List Polygon) : Bool :=
  let indexed := polygons.map (fun p => (bounds p, polygonEdges p))
  let overlap (left right : Edge × List Edge) :=
    boxesMeet left.1 right.1 &&
      (left.2.any (fun e => right.2.any (badIntersection e)) ||
        left.2.any (fun e => strictInterior right.2 e.start || strictInterior right.2 e.midpoint) ||
        right.2.any (fun e => strictInterior left.2 e.start || strictInterior left.2 e.midpoint))
  (indexed.zipIdx).all fun (p, i) => (indexed.drop (i+1)).all fun q => !overlap p q

inductive PolygonRefusal where
  | invalidCell
  | duplicateIncidence
  | orientation
  | ambiguousIncidence
  | incompleteIncidences
  deriving DecidableEq, Repr

private def selectPolygonSide {α : Type} (candidates : List α) : Except PolygonRefusal α :=
  match candidates with
  | [side] => .ok side
  | [] => .error .orientation
  | _ => .error .ambiguousIncidence

private def polygonOccurrences (mesh : Mesh2D.Mesh ℚ n ni nb) (polygons : Fin n → Polygon)
    (inside : (f : Fin ni) → Fin (polygons mesh.interior[f].owner).size ×
      Fin (polygons mesh.interior[f].neighbor).size)
    (outside : (f : Fin nb) → Fin (polygons mesh.boundary[f].1).size) :
    List (Fin n × Nat) :=
  ((List.finRange ni).flatMap fun f =>
    [(mesh.interior[f].owner, (inside f).1.val), (mesh.interior[f].neighbor, (inside f).2.val)]) ++
  (List.finRange nb).map (fun f => (mesh.boundary[f].1, (outside f).val))

private def allPolygonEdges (polygons : Fin n → Polygon) : List Edge :=
  (List.finRange n).flatMap (polygonEdges ∘ polygons)

structure CheckedPolygonGeometry (mesh : Mesh2D.Mesh ℚ n ni nb)
    (polygons : Fin n → Polygon) (prescribed : Fin nb → Option Point) where
  interior : (f : Fin ni) → Fin (polygons mesh.interior[f].owner).size ×
    Fin (polygons mesh.interior[f].neighbor).size
  exterior : (f : Fin nb) → Fin (polygons mesh.boundary[f].1).size
  volumes : ∀ i, 3 ≤ (polygons i).size ∧ 0 < mesh.volume[i] ∧
    mesh.volume[i] = polygonVolume (polygons i) ∧ simplePolygon (polygons i) = true
  interiorEdges : ∀ f : Fin ni,
    let record := mesh.interior[f]
    let edge := polygonEdge (polygons record.owner) (interior f).1
    (0, 0) ≠ record.area ∧ edge.outward = record.area ∧
      polygonEdge (polygons record.neighbor) (interior f).2 = edge.reverse ∧
      rawMultiplicity (allPolygonEdges polygons) edge = 2
  exteriorEdges : ∀ f : Fin nb,
    let record := mesh.boundary[f]
    let edge := polygonEdge (polygons record.1) (exterior f)
    (0, 0) ≠ record.2 ∧ edge.outward = record.2 ∧
      (prescribed f = none ∨ prescribed f = some edge.midpoint) ∧
      rawMultiplicity (allPolygonEdges polygons) edge = 1
  partition : ∀ i (side : Fin (polygons i).size),
    (polygonOccurrences mesh polygons interior exterior).count (i, side.val) = 1
  closure : ∀ i, incidenceAreaSum mesh i = (0, 0)

def CheckedPolygonGeometry.sample
    {mesh : Mesh2D.Mesh ℚ n ni nb} {polygons : Fin n → Polygon} {prescribed : Fin nb → Option Point}
    (checked : CheckedPolygonGeometry mesh polygons prescribed) (f : Fin nb) : Point :=
  (polygonEdge (polygons mesh.boundary[f].1) (checked.exterior f)).midpoint

def polygonIncidenceCount (sizes : List Nat) (inside outside : Nat) : Bool :=
  2 * inside + outside == sizes.sum

/-- Validate cardinality, exact geometry and incidence before admitting a native first-order stage. -/
def checkPolygonGeometry (mesh : Mesh2D.Mesh ℚ n ni nb) (polygons : Fin n → Polygon)
    (prescribed : Fin nb → Option Point) :
    Except PolygonRefusal (CheckedPolygonGeometry mesh polygons prescribed) := do
  unless polygonIncidenceCount ((List.finRange n).map (fun i => (polygons i).size)) ni nb do
    throw PolygonRefusal.incompleteIncidences
  let .isTrue volumes := (inferInstance : Decidable (∀ i : Fin n,
    3 ≤ (polygons i).size ∧ 0 < mesh.volume[i] ∧
    mesh.volume[i] = polygonVolume (polygons i) ∧ simplePolygon (polygons i) = true)) | throw PolygonRefusal.invalidCell
  let edgeCounts := countKeys ((allPolygonEdges polygons).map edgeKey)
  let inside ← Vector.ofFnM fun f : Fin ni => do
    let record := mesh.interior[f]
    let owned := polygons record.owner
    let neighbor := polygons record.neighbor
    let candidates := (List.finRange owned.size).flatMap fun side =>
      let edge := polygonEdge owned side
      if record.area == (0, 0) || edge.outward != record.area || edgeMultiplicity edgeCounts edge != 2 then []
      else ((List.finRange neighbor.size).filter (fun j => polygonEdge neighbor j == edge.reverse)).map
        (fun j => (side, j))
    let (i, j) ← selectPolygonSide (α := Fin owned.size × Fin neighbor.size) candidates
    return (i.val, j.val)
  let outside ← Vector.ofFnM fun f : Fin nb => do
    let record := mesh.boundary[f]
    let polygon := polygons record.1
    let candidates := (List.finRange polygon.size).filter fun side =>
      let edge := polygonEdge polygon side
      record.2 != (0, 0) && edge.outward == record.2 &&
      (prescribed f).all (· == edge.midpoint) && edgeMultiplicity edgeCounts edge == 1
    Fin.val <$> selectPolygonSide (α := Fin polygon.size) candidates
  let .isTrue insideBounds := (inferInstance : Decidable (∀ f : Fin ni,
    inside[f].1 < (polygons mesh.interior[f].owner).size ∧
      inside[f].2 < (polygons mesh.interior[f].neighbor).size)) | throw PolygonRefusal.orientation
  let .isTrue outsideBounds := (inferInstance : Decidable (∀ f : Fin nb,
    outside[f] < (polygons mesh.boundary[f].1).size)) | throw PolygonRefusal.orientation
  let insideAt (f : Fin ni) :
      Fin (polygons mesh.interior[f].owner).size × Fin (polygons mesh.interior[f].neighbor).size :=
    ⟨⟨inside[f].1, (insideBounds f).1⟩, ⟨inside[f].2, (insideBounds f).2⟩⟩
  let outsideAt (f : Fin nb) : Fin (polygons mesh.boundary[f].1).size :=
    ⟨outside[f], outsideBounds f⟩
  let .isTrue interiorEdges := (inferInstance : Decidable (∀ f : Fin ni,
    let record := mesh.interior[f]
    let edge := polygonEdge (polygons record.owner) (insideAt f).1
    (0, 0) ≠ record.area ∧ edge.outward = record.area ∧
      polygonEdge (polygons record.neighbor) (insideAt f).2 = edge.reverse ∧
      edgeMultiplicity edgeCounts edge = 2)) | throw PolygonRefusal.orientation
  let .isTrue exteriorEdges := (inferInstance : Decidable (∀ f : Fin nb,
    let record := mesh.boundary[f]
    let edge := polygonEdge (polygons record.1) (outsideAt f)
    (0, 0) ≠ record.2 ∧ edge.outward = record.2 ∧
      (prescribed f = none ∨ prescribed f = some edge.midpoint) ∧
      edgeMultiplicity edgeCounts edge = 1)) | throw PolygonRefusal.orientation
  let occurrences := polygonOccurrences mesh polygons insideAt outsideAt
  let cover := countKeys occurrences
  unless distinctKeys occurrences cover do throw PolygonRefusal.duplicateIncidence
  let .isTrue partition := (inferInstance : Decidable (∀ i : Fin n, ∀ side : Fin (polygons i).size,
    cover.getD (i, side.val) 0 = 1)) | throw PolygonRefusal.incompleteIncidences
  let x := scatterAreaComponent mesh Prod.fst
  let y := scatterAreaComponent mesh Prod.snd
  let .isTrue closed := (inferInstance : Decidable (∀ i : Fin n, x[i] = 0 ∧ y[i] = 0))
    | throw PolygonRefusal.incompleteIncidences
  unless conformingPolygons ((List.finRange n).map polygons) do throw PolygonRefusal.invalidCell
  return ⟨insideAt, outsideAt, volumes,
    (by simpa only [edgeCounts, edgeMultiplicity_sound] using interiorEdges),
    (by simpa only [edgeCounts, edgeMultiplicity_sound] using exteriorEdges),
    (by simpa only [cover, countKeys_sound, HashMap.getD_empty, Nat.zero_add] using partition),
    checkedAreaClosure mesh closed⟩

theorem polygon_geometry_sound
    (mesh : Mesh2D.Mesh ℚ n ni nb) (polygons : Fin n → Polygon) (prescribed : Fin nb → Option Point)
    (checked : CheckedPolygonGeometry mesh polygons prescribed)
    (_success : checkPolygonGeometry mesh polygons prescribed = .ok checked) :
    (∀ i : Fin n, (0 : ℚ) < mesh.volume[i] ∧ mesh.volume[i] = polygonVolume (polygons i) ∧
      simplePolygon (polygons i) = true ∧ incidenceAreaSum mesh i = (0, 0)) ∧
    (∀ f : Fin ni,
      let record := mesh.interior[f]
      let edge := polygonEdge (polygons record.owner) (checked.interior f).1
      edge.outward = record.area ∧ polygonEdge (polygons record.neighbor) (checked.interior f).2 = edge.reverse) ∧
    (∀ f : Fin nb,
      (polygonEdge (polygons mesh.boundary[f].1) (checked.exterior f)).outward = mesh.boundary[f].2 ∧
      (prescribed f = none ∨ prescribed f = some (checked.sample f))) ∧
    (∀ i (side : Fin (polygons i).size),
      (polygonOccurrences mesh polygons checked.interior checked.exterior).count (i, side.val) = 1) :=
  ⟨fun i => ⟨(checked.volumes i).2.1, (checked.volumes i).2.2.1,
      (checked.volumes i).2.2.2, checked.closure i⟩,
    fun f => ⟨(checked.interiorEdges f).2.1, (checked.interiorEdges f).2.2.1⟩,
    fun f => ⟨(checked.exteriorEdges f).2.1, (checked.exteriorEdges f).2.2.1⟩,
    checked.partition⟩

end CFDLean.Exec.FV.Contracts.EulerBoundary
