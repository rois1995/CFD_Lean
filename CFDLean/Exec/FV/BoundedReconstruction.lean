import CFDLean.Discrete.Periodic.WenoStencil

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
    (widths : Vector α n) : Vector α (n + 1) :=
  Vector.ofFn fun j => (widths.toArray.take j.val).foldl (· + ·) 0

/-- Extend interior cell averages to one auxiliary interval using the primitive
interpolant at the interior edges. Coordinates increase into the domain,
starting at zero, at either physical end. This constructs no exterior flux state. -/
def extensionWeights {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Zero α] [OfNat α 1]
    [LT α] [DecidableLT α] {n : Nat}
    (valid : α → Bool) (widths : Vector α n) (lo hi : α) : Option (Vector α n) := do
  if n == 0 || !valid lo || !valid hi || !(decide (lo < hi)) || decide (0 < hi) then none else
    let edges := prefixEdges widths
    if !(List.finRange n).all (fun i =>
        valid widths[i] && valid edges[i.succ] && decide (edges[i.castSucc] < edges[i.succ])) then none else
      let basis (x : α) (j : Fin (n+1)) :=
        (List.finRange (n+1)).foldl (fun value k =>
          if k == j then value else value * ((x-edges[k]) / (edges[j]-edges[k]))) 1
      let primitive := Vector.ofFn fun j : Fin (n+1) => (basis hi j - basis lo j) / (hi-lo)
      let coefficients := Vector.ofFn fun i : Fin n =>
        widths[i] * ((List.finRange (n+1)).foldl
          (fun value j => if i.val < j.val then value + primitive[j] else value) 0)
      if coefficients.toArray.all valid then some coefficients else none

/-- Apply one verified geometric extension to a line's cell averages. -/
def extendAverage {α : Type} [Add α] [Mul α] [Zero α] {n : Nat}
    (coefficients means : Vector α n) : α :=
  (List.finRange n).foldl (fun value i => value + coefficients[i] * means[i]) 0


/-- Cell average of a monomial on a nondegenerate interval. -/
def averageMoment (lo hi : Rat) (degree : Nat) : Rat :=
  (hi ^ (degree + 1) - lo ^ (degree + 1)) / (((degree + 1 : Nat) : Rat) * (hi - lo))

def lineMoments {n : Nat} (edges : Vector Rat (n + 1)) (degree : Nat) : Vector Rat n :=
  Vector.ofFn fun i => averageMoment (edges[i.castSucc]) (edges[i.succ]) degree

/-- Verify the proposed geometric coefficients against every required
polynomial moment before accepting them as reconstruction evidence. -/
def extensionMomentsMatch {n : Nat} (coefficients widths : Vector Rat n) (lo hi : Rat) : Bool :=
  let edges := prefixEdges widths
  (List.range n).all fun degree =>
    extendAverage coefficients (lineMoments edges degree) == averageMoment lo hi degree

theorem extensionMomentsMatch_sound {n : Nat} {coefficients widths : Vector Rat n} {lo hi : Rat}
    (passed : extensionMomentsMatch coefficients widths lo hi = true) {degree : Nat}
    (inRange : degree < n) :
    extendAverage coefficients (lineMoments (prefixEdges widths) degree) = averageMoment lo hi degree := by
  have item := (List.all_eq_true.mp passed) degree (List.mem_range.mpr inRange)
  simpa only [beq_iff_eq] using item


/-- Keep the exact moment witness with coefficients computed from decoded geometry. -/
def checkedExtensionWeights {n : Nat} (widths : Vector Rat n) (lo hi : Rat) :
    Option {coefficients : Vector Rat n // extensionMomentsMatch coefficients widths lo hi = true} := do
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
  sources : Vector Nat count
  width : Rat
  coefficients : Vector Rat count

def endRule {count : Nat} (widths : Array Rat) (side : End) (distance : Nat) :
    Option (AuxiliaryRule count) := do
  if count == 0 || count > widths.size || distance == 0 then none else
    let sources : Vector Nat count := Vector.ofFn fun i =>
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

end CFDLean.Exec.FV.BoundedReconstruction
