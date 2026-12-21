import CFDLean.Exec.FV.Contracts.IndexedBalance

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

private def uses {n : Nat} (quad : Fin n → Quad) (e : Edge) : Nat :=
  (List.finRange n).foldl (fun count i =>
    count + ((List.finRange 4).filter fun side =>
      let other := edgeOf (quad i) side
      decide (e = other ∨ e.reverse = other)).length) 0

def incidenceAreaSum {n ni nb : Nat} (mesh : Mesh2D.Mesh ℚ n ni nb) (i : Fin n) : Area ℚ :=
  let interior := fun f : Fin ni => mesh.interior[f]
  let boundary := fun f : Fin nb => mesh.boundary[f]
  let measure := fun component : Area ℚ → ℚ =>
    (∑ f : Fin ni, (if (interior f).owner = i then component (interior f).area else 0) -
      ∑ f : Fin ni, if (interior f).neighbor = i then component (interior f).area else 0) +
      ∑ f : Fin nb, if (boundary f).1 = i then component (boundary f).2 else 0
  (measure Prod.fst, measure Prod.snd)

variable {n ni nb : Nat}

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
  let inside := (List.finRange ni).flatMap fun f =>
    [(mesh.interior[f].owner, ownerSide f), (mesh.interior[f].neighbor, neighborSide f)]
  let outside := (List.finRange nb).map fun f => (mesh.boundary[f].1, outsideSide f)
  if volumes : ∀ i, IsShearedCell (quad i) ∧ 0 < mesh.volume[i] ∧ mesh.volume[i] = quadVolume (quad i) then
    if !decide exterior.Nodup then .error .duplicateIncidence
    else if interiorEdges : ∀ f : Fin ni,
      let record := mesh.interior[f]
      let edge := edgeOf (quad record.owner) (ownerSide f)
      (0, 0) ≠ record.area ∧ edge.outward = record.area ∧
        (edgeOf (quad record.neighbor) (neighborSide f)) = edge.reverse ∧ uses quad edge = 2 then
      if exteriorEdges : ∀ f : Fin nb,
        let record := mesh.boundary[f]
        let edge := edgeOf (quad record.1) (outsideSide f)
        (0, 0) ≠ record.2 ∧ edge.outward = record.2 ∧ edge.midpoint = samples f ∧ uses quad edge = 1 then
        if !decide (inside ++ outside).Nodup then .error .duplicateIncidence
        else if partition : ∀ i : Fin n, ∀ e : Fin 4, (inside ++ outside).count (i, e) = 1 then
          if closed : ∀ i, incidenceAreaSum mesh i = (0, 0) then
            .ok ⟨ownerSide, neighborSide, outsideSide, volumes, interiorEdges, exteriorEdges, closed, partition⟩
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

end CFDLean.Exec.FV.Contracts.EulerBoundary
