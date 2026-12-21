import CFDLean.Exec.FV.Reconstruction1D
import CFDLean.Exec.FV.CartesianWeno

/-! Reconstruction stencil access for lines with physical ends. -/

namespace CFDLean.GradedWeno

def Stencil.map {A B : Type} (f : A → B) (s : Stencil A) : Stencil B :=
  ⟨f s.farLeft, f s.left, f s.center, f s.right, f s.farRight⟩

def Stencil.mapM {A B : Type} {M : Type → Type} [Monad M]
    (f : A → M B) (s : Stencil A) : M (Stencil B) := do
  return ⟨← f s.farLeft, ← f s.left, ← f s.center, ← f s.right, ← f s.farRight⟩

def Stencil.reverse {A : Type} (s : Stencil A) : Stencil A :=
  ⟨s.farRight, s.right, s.center, s.left, s.farLeft⟩

end CFDLean.GradedWeno

namespace CFDLean.Exec.FV.BoundedReconstruction

/-- A signed stencil index either addresses a true cell or requests
an explicit auxiliary average. This accessor never wraps a line. -/
def sample {S : Type} (inside : Array S) (auxiliary : Int → Option S) (index : Int) :
    Except Int S :=
  if 0 ≤ index && index.toNat < inside.size then
    match inside[index.toNat]? with
    | some value => .ok value
    | none => .error index
  else
    match auxiliary index with
    | some value => .ok value
    | none => .error index

theorem sample_interior {S : Type} (inside : Array S) (auxiliary : Int → Option S)
    (index : Int) (lower : 0 ≤ index) (upper : index.toNat < inside.size) :
    sample inside auxiliary index = .ok (inside[index.toNat]'upper) := by
  simp [sample, lower, upper]

theorem sample_missing {S : Type} (inside : Array S) (auxiliary : Int → Option S)
    (index : Int) (outside : ¬ (0 ≤ index ∧ index.toNat < inside.size))
    (absent : auxiliary index = none) :
    sample inside auxiliary index = .error index := by
  simp [sample, outside, absent]

/-- Collect the five oriented inputs before evaluating either endpoint.
Auxiliary values are stencil data independent of the exterior state at the face. -/
def wenoStencil {S : Type} (read : Int → Except Int S) (cell : Nat) :
    Except Int (GradedWeno.Stencil S) :=
  (GradedWeno.gather (· - 1) (· + 1) id (Int.ofNat cell)).mapM read

/-- Compute the two traces with the existing graded WENO weights and moments.
The caller supplies the bounded width-aware stencil and verifies its widths. -/
def wenoTraces {α : Type} [Add α] [Sub α] [Mul α] [Div α] [∀ k, OfNat α k]
    (epsilon : α) (stencil : GradedWeno.Stencil (α × α)) : α × α :=
  let widths := stencil.map Prod.fst
  let values := stencil.map Prod.snd
  (GradedWeno.edge epsilon widths.reverse values.reverse, GradedWeno.edge epsilon widths values)


/-- Physical edge coordinates local to the supplied side of the line. -/
def prefixEdges {α : Type} [Add α] [Zero α] {n : Nat}
    (widths : _root_.Vector α n) : _root_.Vector α (n + 1) :=
  _root_.Vector.ofFn fun j => (widths.toArray.take j.val).foldl (· + ·) 0

/-- Extend interior cell averages to one auxiliary interval using the primitive
interpolant at the interior edges. Coordinates increase into the domain,
starting at zero, at either physical end. This constructs no exterior flux state. -/
def extensionWeights {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Zero α] [OfNat α 1]
    [LT α] [DecidableLT α] {n : Nat}
    (valid : α → Bool) (widths : _root_.Vector α n) (lo hi : α) : Option (_root_.Vector α n) := do
  if n == 0 || !valid lo || !valid hi || !(decide (lo < hi)) || decide (0 < hi) then none else
    let edges := prefixEdges widths
    if !(List.finRange n).all (fun i =>
        valid widths[i] && valid edges[i.succ] && decide (edges[i.castSucc] < edges[i.succ])) then none else
      let basis (x : α) (j : Fin (n+1)) :=
        (List.finRange (n+1)).foldl (fun value k =>
          if k == j then value else value * ((x-edges[k]) / (edges[j]-edges[k]))) 1
      let primitive := _root_.Vector.ofFn fun j : Fin (n+1) => (basis hi j - basis lo j) / (hi-lo)
      let coefficients := _root_.Vector.ofFn fun i : Fin n =>
        widths[i] * ((List.finRange (n+1)).foldl
          (fun value j => if i.val < j.val then value + primitive[j] else value) 0)
      if coefficients.toArray.all valid then some coefficients else none

/-- Apply one verified geometric extension to a line's cell averages. -/
def extendAverage {α : Type} [Add α] [Mul α] [Zero α] {n : Nat}
    (coefficients means : _root_.Vector α n) : α :=
  (List.finRange n).foldl (fun value i => value + coefficients[i] * means[i]) 0


/-- Cell average of a monomial on a nondegenerate interval. -/
def averageMoment (lo hi : Rat) (degree : Nat) : Rat :=
  (hi ^ (degree + 1) - lo ^ (degree + 1)) / (((degree + 1 : Nat) : Rat) * (hi - lo))

def lineMoments {n : Nat} (edges : _root_.Vector Rat (n + 1)) (degree : Nat) : _root_.Vector Rat n :=
  _root_.Vector.ofFn fun i => averageMoment (edges[i.castSucc]) (edges[i.succ]) degree

/-- Verify the proposed geometric coefficients against every required
polynomial moment before accepting them as reconstruction evidence. -/
def extensionMomentsMatch {n : Nat} (coefficients widths : _root_.Vector Rat n) (lo hi : Rat) : Bool :=
  let edges := prefixEdges widths
  (List.range n).all fun degree =>
    extendAverage coefficients (lineMoments edges degree) == averageMoment lo hi degree

theorem extensionMomentsMatch_sound {n : Nat} {coefficients widths : _root_.Vector Rat n} {lo hi : Rat}
    (passed : extensionMomentsMatch coefficients widths lo hi = true) {degree : Nat}
    (inRange : degree < n) :
    extendAverage coefficients (lineMoments (prefixEdges widths) degree) = averageMoment lo hi degree := by
  have item := (List.all_eq_true.mp passed) degree (List.mem_range.mpr inRange)
  simpa only [beq_iff_eq] using item


/-- Keep the exact moment witness with coefficients computed from decoded geometry. -/
def checkedExtensionWeights {n : Nat} (widths : _root_.Vector Rat n) (lo hi : Rat) :
    Option {coefficients : _root_.Vector Rat n // extensionMomentsMatch coefficients widths lo hi = true} := do
  let coefficients ← extensionWeights (fun _ => true) widths lo hi
  if witness : extensionMomentsMatch coefficients widths lo hi = true then
    some ⟨coefficients, witness⟩
  else none


inductive End where
  | left
  | right

/-- Precompute an extension from the specified end, indexing only cells of that line.
Distance one denotes the first auxiliary cell across the patch. -/
structure AuxiliaryRule (count : Nat) where
  sources : _root_.Vector Nat count
  width : Rat
  coefficients : _root_.Vector Rat count

def endRule {count : Nat} (widths : Array Rat) (side : End) (distance : Nat) :
    Option (AuxiliaryRule count) := do
  if count == 0 || count > widths.size || distance == 0 then none else
    let sources : _root_.Vector Nat count := _root_.Vector.ofFn fun i =>
      match side with
      | .left => i.val
      | .right => widths.size - 1 - i.val
    let sourceWidths ← sources.mapM fun i => widths[i]?
    let nearest ← sourceWidths.toArray[0]?
    let lo := -((distance : Rat) * nearest)
    let hi := -((distance - 1 : Nat) * nearest)
    let coefficients ← checkedExtensionWeights sourceWidths lo hi
    some ⟨sources, nearest, coefficients.val⟩

/-- Apply the rule using present cell data, without querying any patch law. -/
def AuxiliaryRule.apply {α : Type} [Add α] [Mul α] [Zero α] {count : Nat}
    (rule : AuxiliaryRule count) (fromRat : Rat → α) (values : Array α) : Option α := do
  let inside ← rule.sources.mapM fun i => values[i]?
  return extendAverage (rule.coefficients.map fromRat) inside


/-- The reconstruction view of one bounded line. It owns only geometric
widths and exact auxiliary averages, leaving the physical patch laws separate. -/
structure LineStencil (order reach : Nat) where
  widths : Array Rat
  left : _root_.Vector (AuxiliaryRule order) reach
  right : _root_.Vector (AuxiliaryRule order) reach

def LineStencil.prepare (order reach : Nat) (widths : Array Rat) :
    Option (LineStencil order reach) := do
  if widths.isEmpty || !widths.all (fun width => decide (0 < width)) then none else
    let offsets := _root_.Vector.ofFn fun i : Fin reach => i.val + 1
    let left ← offsets.mapM (endRule (count := order) widths .left)
    let right ← offsets.mapM (endRule (count := order) widths .right)
    return ⟨widths, left, right⟩

/-- Resolve an index in the geometric view once for both the width and state readers. -/
private def LineStencil.source {order reach : Nat} (line : LineStencil order reach)
    (index : Int) : Option (Sum (Nat × Rat) (AuxiliaryRule order)) :=
  if index < 0 then
    line.left.toArray[index.natAbs - 1]?.map Sum.inr
  else if h : index.toNat < line.widths.size then
    some (.inl (index.toNat, line.widths[index.toNat]'h))
  else
    line.right.toArray[index.toNat - line.widths.size]?.map Sum.inr

def LineStencil.widthAt {order reach : Nat} (line : LineStencil order reach) (index : Int) :
    Except Int Rat :=
  match line.source index with
  | some (.inl (_, width)) => .ok width
  | some (.inr rule) => .ok rule.width
  | none => .error index

/-- Arithmetic-specific evaluation of a line view at an explicit signed index. -/
def LineStencil.read {α : Type} [Add α] [Mul α] [Zero α] {order reach : Nat}
    (line : LineStencil order reach) (fromRat : Rat → α) (values : Array α)
    (index : Int) : Except Int (α × α) := do
  unless values.size == line.widths.size do throw index
  let some source := line.source index | throw index
  match source with
  | .inl (i, width) =>
    let some value := values[i]? | throw index
    return (fromRat width, value)
  | .inr rule =>
    let some value := rule.apply fromRat values | throw index
    return (fromRat rule.width, value)

/-- Use the same graded WENO operator in a bounded normal or transverse line.
Validate converted widths before evaluating the existing candidate formula. -/
def LineStencil.wenoCell {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Zero α]
    [LT α] [DecidableLT α] [∀ k, OfNat α k]
    (line : LineStencil 5 2) (valid : α → Bool) (fromRat : Rat → α)
    (epsilon : α) (values : Array α) (cell : Nat) : Except Int (α × α) := do
  unless cell < line.widths.size && valid epsilon && 0 < epsilon do throw (Int.ofNat cell)
  let read (i : Int) := do
    let pair ← line.read fromRat values i
    unless valid pair.1 && 0 < pair.1 && valid pair.2 do throw i
    return pair
  let output := wenoTraces epsilon (← wenoStencil read cell)
  unless valid output.1 && valid output.2 do throw (Int.ofNat cell)
  return output


/-- Reuse the width-aware MUSCL kernel at the center of the supplied
three-cell stencil. Both neighboring indices are internal to that local view. -/
def LineStencil.musclCell {α : Type} {order : Nat} [Scalar α] [LT α] [DecidableLT α]
    (line : LineStencil order 1) (valid : α → Bool) (fromRat : Rat → α)
    (limit : α → α → α) (values : Array α) (cell : Nat) : Except Int (α × α) := do
  unless cell < line.widths.size do throw (Int.ofNat cell)
  let read (index : Int) := do
    let pair ← line.read fromRat values index
    unless valid pair.1 && 0 < pair.1 && valid pair.2 do throw index
    return pair
  let i := Int.ofNat cell
  let samples := #v[← read (i-1), ← read i, ← read (i+1)]
  let widths := (samples.map Prod.fst).get
  let states := (samples.map Prod.snd).get
  let reconstruct := Internal.muscl1D (width := widths) (unitArea := fromRat 1) .canonical limit
  let left := reconstruct states 1 (1, false)
  let right := reconstruct states 1 (1, true)
  unless valid left && valid right do throw i
  return (left, right)


/-- Use the existing uniform transverse polynomial only on a uniformly spaced
logical line, with its missing averages supplied by the checked bounded view. -/
def LineStencil.uniformWenoTransverse {α : Type} [Scalar α] [∀ k, OfNat α k]
    [LT α] [DecidableLT α]
    (line : LineStencil 5 2) (valid : α → Bool) (fromRat : Rat → α)
    (epsilon : α) (values : Array α) (cell : Nat) :
    Except String (α × CartesianWeno.Polynomial α) := do
  let some width := line.widths[cell]? | throw "transverse-cell-outside-line"
  unless line.widths.all (· == width) do throw "transverse-widths-not-uniform"
  unless valid epsilon && 0 < epsilon do throw "invalid-transverse-epsilon"
  let read (i : Int) := do
    let pair ← line.read fromRat values i
    unless valid pair.1 && 0 < pair.1 && valid pair.2 do throw i
    return pair.2
  let stencil ← (wenoStencil read cell).mapError fun i => s!"invalid-transverse-sample-{i}"
  let polynomial := CartesianWeno.transverse epsilon stencil
  unless polynomial.toArray.all valid do throw "nonfinite-transverse-polynomial"
  return (stencil.center, polynomial)

end CFDLean.Exec.FV.BoundedReconstruction
