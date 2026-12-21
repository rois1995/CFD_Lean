import CFDLean.Exec.FV.BoundedReconstruction

/-! Exact geometry for transverse cell-average fits on graded tensor lines. -/

namespace CFDLean.Exec.FV.BoundedReconstruction

/-- Weights for each nonconstant coefficient of the owner-width polynomial. -/
abbrev PolynomialWeights (n : Nat) := _root_.Vector (_root_.Vector Rat n) 4

/-- Differentiate the primitive interpolant written in its Lagrange basis.
The fit uses owner-width coordinates centered in the owner cell. -/
def polynomialWeights {n : Nat} (edges : _root_.Vector Rat (n + 1)) : PolynomialWeights n :=
  let basis (j : Fin (n+1)) :=
    (List.finRange (n+1)).foldl (fun (p : _root_.Vector Rat 6) k =>
      if k == j then p else
        _root_.Vector.ofFn fun d =>
          let prior := if d.val == 0 then 0 else p.toArray[d.val - 1]?.getD 0
          (prior - edges[k] * p[d]) / (edges[j] - edges[k]))
      #v[1, 0, 0, 0, 0, 0]
  let primitive := _root_.Vector.ofFn basis
  _root_.Vector.ofFn fun degree => _root_.Vector.ofFn fun i : Fin n =>
    let derivative := (List.finRange (n+1)).foldl
      (fun sum j => if i.val < j.val then sum + primitive[j][degree.val+2] else sum) 0
    ((degree.val+2 : Nat) : Rat) * (edges[i.succ] - edges[i.castSucc]) * derivative

/-- The nonconstant rows must reproduce every monomial of the fit,
including their zero response on constants. -/
def polynomialMomentsMatch {n : Nat} (weights : PolynomialWeights n)
    (edges : _root_.Vector Rat (n+1)) : Bool :=
  (List.finRange 4).all fun k =>
    (List.range n).all fun degree =>
      extendAverage weights[k] (lineMoments edges degree) == if degree == k.val + 1 then 1 else 0

theorem polynomialMomentsMatch_sound {n : Nat} {weights : PolynomialWeights n}
    {edges : _root_.Vector Rat (n+1)} (passed : polynomialMomentsMatch weights edges = true)
    (k : Fin 4) {degree : Nat} (inRange : degree < n) :
    extendAverage weights[k] (lineMoments edges degree) = if degree == k.val + 1 then 1 else 0 := by
  exact beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp passed k (by simp)) degree (List.mem_range.mpr inRange))

def checkedPolynomialWeights {n : Nat} (edges : _root_.Vector Rat (n+1)) :
    Option {weights : PolynomialWeights n // polynomialMomentsMatch weights edges = true} := do
  unless n == 3 || n == 5 do none
  unless (List.finRange n).all (fun i => edges[i.castSucc] < edges[i.succ]) do none
  let weights := polynomialWeights edges
  if witness : polynomialMomentsMatch weights edges = true then
    some ⟨weights, witness⟩
  else none

/-- Reuse one verified geometric fit for every conserved component of the line.
Differences from the owner mean preserve a constant state exactly in binary64. -/
def applyPolynomialWeights {α : Type} [Add α] [Sub α] [Mul α] [Zero α] {n : Nat}
    (weights : PolynomialWeights n) (fromRat : Rat → α) (center : α)
    (values : _root_.Vector α n) : CartesianWeno.Polynomial α :=
  let differences := values.map (· - center)
  weights.map fun coefficients => extendAverage (coefficients.map fromRat) differences

/-- The three candidate fits and the optimal fit use the same normalized chart. -/
structure TransverseFits where
  optimal : PolynomialWeights 5
  candidates : _root_.Vector (PolynomialWeights 3) 3

def TransverseFits.prepare (widths : GradedWeno.Stencil Rat) : Option TransverseFits := do
  unless 0 < widths.center do none
  let edges := prefixEdges #v[widths.farLeft, widths.left, widths.center, widths.right, widths.farRight]
  let center := (edges[2] + edges[3]) / 2
  let normalized := edges.map (fun x => (x - center) / widths.center)
  let optimal ← checkedPolynomialWeights (n := 5) normalized
  let positions := _root_.Vector.ofFn fun s : Fin 3 => s
  let candidates ← positions.mapM fun s => do
    let edges := _root_.Vector.ofFn fun i : Fin 4 => normalized[s.val + i.val]
    return (← checkedPolynomialWeights (n := 3) edges).val
  return ⟨optimal.val, candidates⟩

/-- Cache the moment fits for a graded normal/transverse stencil at its owner. -/
def LineStencil.transverseFits (line : LineStencil 5 2) (cell : Nat) : Except String TransverseFits := do
  unless cell < line.widths.size do throw "transverse-cell-outside-line"
  let widths ← (wenoStencil line.widthAt cell).mapError fun i => s!"missing-transverse-width-{i}"
  let some fit := TransverseFits.prepare widths | throw "invalid-transverse-moments"
  return fit

/-- Fit the graded cell averages, then apply the same nonlinear blend as the uniform chart. -/
def TransverseFits.evaluate {α : Type} [Scalar α] [∀ k, OfNat α k]
    (fit : TransverseFits) (fromRat : Rat → α) (epsilon : α) (u : GradedWeno.Stencil α) :
    CartesianWeno.Polynomial α :=
  let optimal := applyPolynomialWeights fit.optimal fromRat u.center
    #v[u.farLeft, u.left, u.center, u.right, u.farRight]
  let left := applyPolynomialWeights fit.candidates[0] fromRat u.center #v[u.farLeft, u.left, u.center]
  let middle := applyPolynomialWeights fit.candidates[1] fromRat u.center #v[u.left, u.center, u.right]
  let right := applyPolynomialWeights fit.candidates[2] fromRat u.center #v[u.center, u.right, u.farRight]
  CartesianWeno.blendTransverse epsilon optimal left middle right

def LineStencil.gradedWenoTransverse {α : Type} [Scalar α] [∀ k, OfNat α k]
    [LT α] [DecidableLT α]
    (line : LineStencil 5 2) (fit : TransverseFits) (valid : α → Bool) (fromRat : Rat → α)
    (epsilon : α) (values : Array α) (cell : Nat) :
    Except String (α × CartesianWeno.Polynomial α) := do
  unless valid epsilon && 0 < epsilon do throw "invalid-transverse-epsilon"
  let read (i : Int) := do
    let pair ← line.read fromRat values i
    unless valid pair.2 do throw i
    return pair.2
  let stencil ← (wenoStencil read cell).mapError fun i => s!"invalid-transverse-sample-{i}"
  let polynomial := fit.evaluate fromRat epsilon stencil
  unless polynomial.toArray.all valid do throw "nonfinite-transverse-polynomial"
  return (stencil.center, polynomial)

end CFDLean.Exec.FV.BoundedReconstruction
