import CFDLean.Discrete.PeriodicMesh2D
import CFDLean.Discrete.Periodic.WenoStencil
import CFDLean.Exec.FV.Fixed2DCompatibility
import CFDLean.Exec.MusclKernel

/-! WENO reconstruction and face quadrature for the periodic Cartesian finite-volume mesh. -/
namespace CFDLean.Exec.FV.CartesianWeno

open Mesh2D (Area Values)

variable {α S : Type} {n : Nat} [Scalar α] [∀ k, OfNat α k]

/-- Nodes use the unit-width face coordinate. Weights integrate the face average. -/
abbrev Quadrature (α : Type) := _root_.Vector (α × α) 3

def square (a : α) : α := a * a

/-- Nonconstant coefficients in the zero-mean basis ξ, ξ²−1/12, ξ³, ξ⁴−1/80. -/
abbrev Polynomial (α : Type) := _root_.Vector α 4

def evaluate (mean : α) (p : Polynomial α) (x : α) : α :=
  let xx := square x
  let averageSquare : α := (1 : α) / (12 : α)
  let averageFourth : α := (1 : α) / (80 : α)
  mean + (p[0] * x + p[1] * (xx - averageSquare) + p[2] * xx * x + p[3] * (square xx - averageFourth))

/-- Integral of the squared derivatives of orders one through four on the unit cell.
Each line uses the orthogonal Legendre basis on the cell. -/
def smoothness (p : Polynomial α) : α :=
  let b := p[0]
  let c := p[1]
  let d := p[2]
  let e := p[3]
  square (b + d / 4) + square (c + 3 * e / 10) / 3 + square (d / 2) / 5 + square (e / 5) / 7 +
    square (2 * c + e) + square (3 * d) / 3 + square (2 * e) / 5 +
    square (6 * d) + square (12 * e) / 3 + square (24 * e)

/-- Use the same nonlinear blend for cell-average fits on each transverse chart. -/
def blendTransverse (epsilon : α) (opt left middle right : Polynomial α) : Polynomial α :=
  let central : Polynomial α := _root_.Vector.ofFn fun k => 2 * opt[k] - (left[k] + middle[k] + right[k]) / 3
  let a := epsilon + smoothness central
  let b := epsilon + smoothness left
  let c := epsilon + smoothness middle
  let d := epsilon + smoothness right
  let smallest := Scalar.min a (Scalar.min b (Scalar.min c d))
  -- Divide by the smallest denominator first to avoid squaring tiny denominators.
  let wa := 3 * square (smallest / a)
  let wb := square (smallest / b)
  let wc := square (smallest / c)
  let wd := square (smallest / d)
  let total := wa + wb + wc + wd
  _root_.Vector.ofFn fun k => (wa * central[k] + wb * left[k] + wc * middle[k] + wd * right[k]) / total

/-- Transverse CWENO. The three quadratic polynomials fit consecutive triples of cell averages.
The fourth polynomial makes the positive ideal blend (1/2, 1/6, 1/6, 1/6) equal the quartic
that fits all five averages. Coefficients use differences from the central mean. -/
def transverse (epsilon : α) (u : GradedWeno.Stencil α) : Polynomial α :=
  let l₂ := u.farLeft - u.center
  let l := u.left - u.center
  let r := u.right - u.center
  let r₂ := u.farRight - u.center
  let opt : Polynomial α := #v[
    5 * (l₂ - r₂) / 48 + 17 * (r - l) / 24,
    3 * (l + r) / 4 - (l₂ + r₂) / 16,
    (r₂ - l₂) / 12 + (l - r) / 6,
    (l₂ + r₂) / 24 - (l + r) / 6]
  let left : Polynomial α := #v[l₂ / 2 - 2 * l, l₂ / 2 - l, 0, 0]
  let middle : Polynomial α := #v[(r - l) / 2, (l + r) / 2, 0, 0]
  let right : Polynomial α := #v[2 * r - r₂ / 2, r₂ / 2 - r, 0, 0]
  blendTransverse epsilon opt left middle right

def shiftCell (alongX : Bool) (shift : Fin n → Fin n) :
    PeriodicMesh2D.Cell n → PeriodicMesh2D.Cell n :=
  fun (row, column) => if alongX then (row, shift column) else (shift row, column)

def shiftFace (shift : Fin n → Fin n) (face : Fin (2 * (n * n))) : Fin (2 * (n * n)) :=
  let index := PeriodicMesh2D.faceIndex n
  let (direction, cell) := index.symm face
  index (direction, shiftCell (direction != 0) shift cell)

/-- The normal finite-volume reconstruction gives a face average for each side in each row
or column. Retain the component values for the transverse pass. -/
def normalTraces (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (coordinates : Components α S) (epsilon : α) (u : Values S (n * n)) :
    Values (S × S) (2 * (n * n)) :=
  let index := PeriodicMesh2D.cellIndex n
  let widths : GradedWeno.Stencil α := ⟨1, 1, 1, 1, 1⟩
  _root_.Vector.ofFn fun f =>
    let horizontal := ((PeriodicMesh2D.faceIndex n).symm f).1 == 0
    let shift (step : Fin n → Fin n) (cell : Fin (n * n)) := index (shiftCell horizontal step (index.symm cell))
    let read (prev next : Fin n → Fin n) (i : Fin (n * n)) :=
      let values := _root_.Vector.ofFn fun k =>
        GradedWeno.edge epsilon widths
          (GradedWeno.gather (shift prev) (shift next) (fun j => coordinates.unpack u[j] k) i)
      coordinates.pack values.get
    let inside := grid.interior[f]
    (read prevIdx nextIdx inside.owner, read nextIdx prevIdx inside.neighbor)

/-- The unselected transverse points used by the side admissibility test. -/
@[inline] def sideCandidates (coordinates : Components α S) (epsilon : α)
    (quadrature : Quadrature α) (u : Fin (2 * (n * n)) → S)
    (f : Fin (2 * (n * n))) : _root_.Vector S 3 :=
  let polynomials : _root_.Vector (Polynomial α) coordinates.count := _root_.Vector.ofFn fun k =>
    transverse epsilon (GradedWeno.gather (shiftFace prevIdx) (shiftFace nextIdx) (fun i => coordinates.unpack (u i) k) f)
  quadrature.map fun (x, _) =>
    let values := _root_.Vector.ofFn fun k => evaluate (coordinates.unpack (u f) k) polynomials[k] x
    coordinates.pack values.get

/-- Use all raw transverse points or fall back on the same cell mean at every point. -/
def sideSamples (coordinates : Components α S) (valid : S → Bool) (epsilon : α)
    (quadrature : Quadrature α) (u : Fin (2 * (n * n)) → S) (f : Fin (2 * (n * n)))
    (mean : S) : _root_.Vector S 3 :=
  let points := sideCandidates coordinates epsilon quadrature u f
  if points.toArray.all valid then points else _root_.Vector.replicate 3 mean

/-- Apply the ordinary side-wide fallback to the already computed raw quadrature points. -/
def selectSide (valid : S → Bool) (points : _root_.Vector S 3) (mean : S) : _root_.Vector S 3 :=
  if points.toArray.all valid then points else _root_.Vector.replicate 3 mean

theorem sideSamples_eq_selectSide (coordinates : Components α S) (valid : S → Bool) (epsilon : α)
    (quadrature : Quadrature α) (u : Fin (2 * (n * n)) → S)
    (f : Fin (2 * (n * n))) (mean : S) :
    sideSamples coordinates valid epsilon quadrature u f mean =
      selectSide valid (sideCandidates coordinates epsilon quadrature u f) mean := rfl

/-- Sample both sides at common quadrature points. An inadmissible side falls back to its
cell mean at every point of that face. -/
def faceSamples (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (coordinates : Components α S) (valid : S → Bool) (epsilon : α)
    (quadrature : Quadrature α) (u : Values S (n * n)) : Values (_root_.Vector S 3 × _root_.Vector S 3) (2 * (n * n)) :=
  let normal := normalTraces grid coordinates epsilon u
  _root_.Vector.ofFn fun f =>
    let inside := grid.interior[f]
    let left := sideSamples (n := n) coordinates valid epsilon quadrature (fun i => normal[i].1) f u[inside.owner]
    let right := sideSamples (n := n) coordinates valid epsilon quadrature (fun i => normal[i].2) f u[inside.neighbor]
    (left, right)

/-- The transverse polynomial of one conserved cell component. -/
def linePolynomial (epsilon : α) (u : Fin (n * n) → α)
    (normalX : Bool) (cell : Fin (n * n)) : Polynomial α :=
  let index := PeriodicMesh2D.cellIndex n
  let move (step : Fin n → Fin n) (i : Fin (n * n)) :=
    index (shiftCell (!normalX) step (index.symm i))
  transverse epsilon (GradedWeno.gather (move prevIdx) (move nextIdx) u cell)

/-- The conserved line means at the same transverse nodes used by the face rule.
The stencil here holds cell averages, rather than normal reconstructed endpoints. -/
def lineMeans (coordinates : Components α S) (epsilon : α) (quadrature : Quadrature α)
    (u : Values S (n * n)) (normalX : Bool) (cell : Fin (n * n)) : _root_.Vector S 3 :=
  let p : _root_.Vector (Polynomial α) coordinates.count := _root_.Vector.ofFn fun k =>
    linePolynomial (n := n) epsilon (fun i => coordinates.unpack u[i] k) normalX cell
  quadrature.map fun (x, _) =>
    let values := _root_.Vector.ofFn fun k => evaluate (coordinates.unpack u[cell] k) p[k] x
    coordinates.pack values.get

theorem lineMeans_component (coordinates : Components α S) (epsilon : α)
    (quadrature : Quadrature α) (u : Values S (n * n)) (normalX : Bool) (cell : Fin (n * n))
    (q : Fin 3) (k : Fin coordinates.count)
    (roundTrip : ∀ values, coordinates.unpack (coordinates.pack values) k = values k) :
    coordinates.unpack (lineMeans coordinates epsilon quadrature u normalX cell)[q] k =
      evaluate (coordinates.unpack u[cell] k)
        (linePolynomial (n := n) epsilon (fun i => coordinates.unpack u[i] k) normalX cell)
        (quadrature[q]).1 := by
  have get (f : Fin coordinates.count → α) : (Vector.ofFn f).get k = f k := by
    change (Vector.ofFn f)[k.val] = f k
    rw [Vector.getElem_ofFn]
  simp only [lineMeans, Fin.getElem_fin, Vector.getElem_map, roundTrip, get, Vector.getElem_ofFn]

/-- Fold the already evaluated oriented transfer at each quadrature occurrence. -/
abbrev integratePoints {A : Type} {q : Nat} (model : Model α A S)
    (weight : Fin q → α) (transfer : Fin q → S) : S :=
  Fin.foldl q (fun total j => model.add total (model.scale (weight j) (transfer j))) model.zero

/-- Integrate one oriented transfer, using the full face area at each quadrature point. -/
abbrev integrate (model : Model α (Area α) S) (flux : NumericalTransfer (Area α) S)
    (quadrature : Quadrature α) (area : Area α) (left right : _root_.Vector S 3) : S :=
  integratePoints model (fun j => quadrature[j].2) (fun j => flux area left[j] right[j])

/-- The oriented face transfers shared by the Cartesian update and its audits. -/
def integratedTransfers (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (model : Model α (Area α) S) (flux : NumericalTransfer (Area α) S)
    (quadrature : Quadrature α) (samples : Values (_root_.Vector S 3 × _root_.Vector S 3) (2 * (n * n))) :
    Values S (2 * (n * n)) :=
  _root_.Vector.ofFn fun i => integrate model flux quadrature grid.interior[i].area samples[i].1 samples[i].2

/-- Use the same prepared quadrature values for the shared advance. -/
def advanceFromSamples (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (topology : Indexed2D.Topology α (n * n) (2 * (n * n)) 0)
    (model : Model α (Area α) S) (flux : NumericalTransfer (Area α) S) (quadrature : Quadrature α)
    (dt : α) (u : Values S (n * n)) (samples : Values (_root_.Vector S 3 × _root_.Vector S 3) (2 * (n * n))) :
    Values S (n * n) :=
  Fixed2D.advanceFromTransfers grid topology model 1 dt u
    (integratedTransfers grid model flux quadrature samples) (_root_.Vector.ofFn Fin.elim0)

/-- Reduce the rates from the three samples in the same order used to prepare a native stage. -/
@[inline] def foldFaceRate {M : Type → Type} [Monad M] (speed : S → S → M α)
    (left right : _root_.Vector S 3) : M α :=
  (List.finRange 3).foldlM (fun best j => do
    let value ← speed left[j] right[j]
    return Scalar.max best value) 0

theorem foldFaceRate_pure (speed : S → S → α) (left right : _root_.Vector S 3) :
    foldFaceRate (M := Id) speed left right =
      Fin.foldl 3 (fun best j => Scalar.max best (speed left[j] right[j])) 0 := rfl

/-- The stage CFL uses the largest valid wave speed among the face quadrature points. -/
def faceRate [LT α] [DecidableLT α] (model : Model α (Area α) S) (valid : α → Bool)
    (area : Area α) (left right : _root_.Vector S 3) : Option α :=
  foldFaceRate (fun l r =>
    if !model.testAdmissible l || !model.testAdmissible r then none else
    let speed := model.speed area l r
    if !valid speed || speed < 0 then none else some speed) left right

/-- With both native guards established the rate agrees with the unguarded ordered fold. -/
theorem faceRate_eq_fold [LT α] [DecidableLT α] (model : Model α (Area α) S) (valid : α → Bool)
    (area : Area α) (left right : _root_.Vector S 3)
    (audit : ∀ j : Fin 3, model.testAdmissible left[j] = true ∧ model.testAdmissible right[j] = true ∧
      valid (model.speed area left[j] right[j]) = true ∧ ¬ model.speed area left[j] right[j] < 0) :
    faceRate model valid area left right =
      some (foldFaceRate (M := Id) (model.speed area) left right) := by
  let check (l r : S) :=
    if !model.testAdmissible l || !model.testAdmissible r then none else
    let speed := model.speed area l r
    if !valid speed || speed < 0 then none else some speed
  have every (j : Fin 3) : check left[j] right[j] = some (model.speed area left[j] right[j]) := by
    simpa [check, Fin.getElem_fin, and_assoc] using audit j
  change foldFaceRate check left right = _
  unfold foldFaceRate
  generalize (List.finRange 3) = points
  generalize (0 : α) = start
  induction points generalizing start with
  | nil => rfl
  | cons j rest ih =>
    rw [List.foldlM_cons, List.foldlM_cons, every j]
    exact ih _

end CFDLean.Exec.FV.CartesianWeno
