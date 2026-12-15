import CFDLean.Exec.FV.Contracts.Multidimensional.EulerLine
import CFDLean.Exec.FV.Contracts.Multidimensional.Thermodynamics

/-! Inspect a line cell's raw conserved traces and reuse the ordinary paired fallback. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.FV1D CFDLean.Exec.FV1D.Compatibility

variable {α : Type} [Scalar α] [ScalarSign α] [∀ k, OfNat α k]

private def packLineState (s : EulerState α) : _root_.Vector α 3 := #v[s 0, s 1, s 2]

omit [Scalar α] [ScalarSign α] [∀ k, OfNat α k] in
private theorem unpackLineState (s : EulerState α) : (packLineState s).get = s := by
  funext k
  fin_cases k <;> rfl

/-- Request the shared unselected traces by using the always-valid callback. -/
def eulerLineRawPairs (method : EulerLineMethod) (dx epsilon : α) (u : Array (EulerState α)) :
    _root_.Vector (EulerState α × EulerState α) u.size :=
  let width := (MeshOption.uniform dx).toWidths u.size
  let pair := match method with
    | .firstOrder => fun (i : Fin u.size) => (u[i], u[i])
    | .vanLeer => eulerMusclCell .vanLeer (fun _ => true) width u
    | .weno => eulerCell .weno epsilon (fun _ => true) width u
  let values := Vector.ofFn fun i =>
    let (left, right) := pair i
    (packLineState left, packLineState right)
  values.map fun (left, right) => (left.get, right.get)

theorem eulerLineRawPairs_get (method : EulerLineMethod) (dx epsilon : α)
    (u : Array (EulerState α)) (i : Fin u.size) :
    (eulerLineRawPairs method dx epsilon u).get i =
      let width := (MeshOption.uniform dx).toWidths u.size
      match method with
      | .firstOrder => (u[i], u[i])
      | .vanLeer => eulerMusclCell .vanLeer (fun _ => true) width u i
      | .weno => eulerCell .weno epsilon (fun _ => true) width u i := by
  unfold eulerLineRawPairs
  change (Vector.map (fun q : _root_.Vector α 3 × _root_.Vector α 3 => (q.1.get, q.2.get))
    (Vector.ofFn _))[i.val] = _
  rw [Vector.getElem_map, Vector.getElem_ofFn]
  cases method <;> simp only [unpackLineState]

def eulerLineSelect (valid : EulerState α → Bool) (u : Array (EulerState α))
    (raw : _root_.Vector (EulerState α × EulerState α) u.size) :
    _root_.Vector (EulerState α × EulerState α) u.size :=
  Vector.ofFn fun i =>
    let (left, right) := raw.get i
    selectEulerPair valid u[i] left right

/-- Use the same undivided van Leer product as the existing nonuniform kernel. -/
def eulerLineSlopeProduct (dx : α) (u : Array (EulerState α)) (i : Fin u.size) (k : Fin 3) : α :=
  let column := u.map (fun x => x k)
  let c : Fin column.size := Fin.cast Array.size_map.symm i
  let widths := (MeshOption.uniform dx).toWidths u.size
  nuBackDiff widths column c * nuFwdDiff widths column c

/-- Per-owner short-circuit choices, in native trace order. -/
def eulerLineBranches (method : EulerLineMethod) (dx epsilon : α)
    (valid : EulerState α → Bool) (u : Array (EulerState α)) : Lean.Json :=
  let raw := eulerLineRawPairs method dx epsilon u
  match method with
  | .firstOrder => .null
  | _ =>
    let choices := raw.toArray.map fun (l, r) =>
      if !valid l then "left-rejected" else if !valid r then "right-rejected" else "selected"
    let signs := if method = .vanLeer then
      Array.ofFn fun i : Fin u.size => Array.ofFn fun k : Fin 3 => ScalarSign.isPos (eulerLineSlopeProduct dx u i k)
      else #[]
    Lean.Json.mkObj [("owner_choices", Lean.toJson choices), ("limiter_signs", Lean.toJson signs)]

theorem eulerLineSelect_profile (method : EulerLineMethod) (dx epsilon : α)
    (valid : EulerState α → Bool) (u : Array (EulerState α)) :
    let width := (MeshOption.uniform dx).toWidths u.size
    (eulerLineSelect valid u (eulerLineRawPairs method dx epsilon u)).get =
      match method with
      | .firstOrder => fun i => (u[i], u[i])
      | .vanLeer => eulerMusclCell .vanLeer valid width u
      | .weno => eulerCell .weno epsilon valid width u := by
  dsimp only
  funext i
  simp only [eulerLineSelect, ofFn_get, eulerLineRawPairs_get]
  cases method
  · simp [selectEulerPair]
  · simp [eulerMusclCell_eq, selectEulerPair]
  · simp [eulerCell, selectEulerPair]

/-- Consume the selected pairs with the accepted ordered two-state and advance operations. -/
def eulerLineFromPairs (method : EulerLineMethod) (dx gamma : α) (sqrt : α → α) (dt : α) (u : Array (EulerState α))
    (pairs : _root_.Vector (EulerState α × EulerState α) u.size) : Array (EulerState α) :=
  let zero : Zero α := match method with
    | .vanLeer => Scalar.toZero
    | _ => Zero.ofOfNat0
  @reconstructedStep α (EulerState α) Scalar.toMul Scalar.toDiv zero
    (euler 1 Scalar.two gamma Scalar.abs sqrt Scalar.max) Scalar.half dt
    ((MeshOption.uniform dx).toWidths u.size) u pairs.get

/-- Shared Euler transfer on a face between the two already selected owner endpoints. -/
def eulerLineTransfer (gamma : α) (sqrt : α → α) (left right : EulerState α) : EulerState α :=
  let model := euler 1 Scalar.two gamma Scalar.abs sqrt Scalar.max
  FV.rusanov (model.toShared left (fun _ => true)) Scalar.half () left right

omit [ScalarSign α] in
theorem eulerLineFromPairs_eq_cells (method : EulerLineMethod) (dx gamma : α) (sqrt : α → α)
    (dt : α) (u : Array (EulerState α)) (pairs : _root_.Vector (EulerState α × EulerState α) u.size) :
    eulerLineFromPairs method dx gamma sqrt dt u pairs = Array.ofFn (fun (i : Fin u.size) k =>
      u[i] k - (dt / dx) *
        (eulerLineTransfer gamma sqrt (pairs.get i).2 (pairs.get (nextIdx i)).1 k -
          eulerLineTransfer gamma sqrt (pairs.get (prevIdx i)).2 (pairs.get i).1 k)) := by
  let z : Zero α := match method with
    | .vanLeer => Scalar.toZero
    | _ => Zero.ofOfNat0
  let w := (MeshOption.uniform dx).toWidths u.size
  change @reconstructedStep α (EulerState α) Scalar.toMul Scalar.toDiv z
    (euler 1 Scalar.two gamma Scalar.abs sqrt Scalar.max) Scalar.half dt w u pairs.get = _
  rw [reconstructedStep_eq_components]
  apply congrArg (Array.ofFn (n := u.size))
  funext i k
  have inside : i.val < w.size := by simp [w, MeshOption.toWidths]
  have width : @widthAt α z w i.val = dx := by
    rw [@widthAt_of_lt α z w _ inside]
    simp [w, MeshOption.toWidths]
  have nextPrevious : nextIdx (prevIdx i) = i := nextOfPrevious i
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  change u[i] k - (dt / @widthAt α z w i.val) *
    (eulerLineTransfer gamma sqrt (pairs.get i).2 (pairs.get (nextIdx i)).1 k -
      eulerLineTransfer gamma sqrt (pairs.get (prevIdx i)).2 (pairs.get (nextIdx (prevIdx i))).1 k) = _
  rw [width, nextPrevious]
  rfl

omit [ScalarSign α] in
@[simp] theorem eulerLineFromPairs_size (method : EulerLineMethod) (dx gamma : α) (sqrt : α → α)
    (dt : α) (u : Array (EulerState α)) (pairs : _root_.Vector (EulerState α × EulerState α) u.size) :
    (eulerLineFromPairs method dx gamma sqrt dt u pairs).size = u.size :=
  (congrArg Array.size (eulerLineFromPairs_eq_cells method dx gamma sqrt dt u pairs)).trans Array.size_ofFn

omit [ScalarSign α] in
theorem eulerLineFromPairs_cell (method : EulerLineMethod) (dx gamma : α) (sqrt : α → α)
    (dt : α) (u : Array (EulerState α)) (pairs : _root_.Vector (EulerState α × EulerState α) u.size)
    (i : Fin u.size) (k : Fin 3) :
    ((eulerLineFromPairs method dx gamma sqrt dt u pairs)[i.val]'(by simp)) k =
      u[i] k - (dt / dx) *
        (eulerLineTransfer gamma sqrt (pairs.get i).2 (pairs.get (nextIdx i)).1 k -
          eulerLineTransfer gamma sqrt (pairs.get (prevIdx i)).2 (pairs.get i).1 k) := by
  have h := congrArg (fun (xs : Array (EulerState α)) => xs[i.val]?)
    (eulerLineFromPairs_eq_cells method dx gamma sqrt dt u pairs)
  have bound : i.val < (eulerLineFromPairs method dx gamma sqrt dt u pairs).size := by simp
  rw [Array.getElem?_eq_getElem bound, Array.getElem?_ofFn] at h
  simp only [dite_eq_left i.isLt] at h
  exact congrFun (Option.some.inj h) k

theorem eulerLineFromPairs_eq_profile (method : EulerLineMethod) (dx gamma epsilon : α)
    (sqrt : α → α) (valid : EulerState α → Bool) (dt : α) (u : Array (EulerState α)) :
    eulerLineFromPairs method dx gamma sqrt dt u (eulerLineSelect valid u (eulerLineRawPairs method dx epsilon u)) =
      eulerLineForward method dx gamma epsilon sqrt valid dt u := by
  unfold eulerLineFromPairs
  rw [eulerLineSelect_profile]
  cases method
  · rw [reconstructedStep_eqGeneric]
    have width (i : Fin u.size) :
        @widthAt α Zero.ofOfNat0 ((MeshOption.uniform dx).toWidths u.size) i.val = dx := by
      have inside : i.val < ((MeshOption.uniform dx).toWidths u.size).size := by simp [MeshOption.toWidths]
      rw [@widthAt_of_lt α Zero.ofOfNat0 ((MeshOption.uniform dx).toWidths u.size) i.val inside]
      simp [MeshOption.toWidths]
    have uniform : (fun i : Fin u.size => @widthAt α Zero.ofOfNat0
        ((MeshOption.uniform dx).toWidths u.size) i.val) = fun _ => dx := funext width
    rw [uniform]
    exact eulerFirstOrderGather_eqProfile gamma sqrt valid dt u (fun _ => dx)
  · exact (eulerMusclStep_eq_reconstructedStep .vanLeer gamma sqrt valid dt
      ((MeshOption.uniform dx).toWidths u.size) u).symm.trans
      (eulerMusclStep_eqGeneric .vanLeer gamma sqrt valid dt ((MeshOption.uniform dx).toWidths u.size) u)
  · exact eulerReconstructedStep_eqProfile .weno epsilon gamma sqrt valid dt _ u

end CFDLean.Exec.FV.Contracts.Multidimensional
