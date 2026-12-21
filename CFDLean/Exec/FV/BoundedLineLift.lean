import CFDLean.Exec.FV.TransverseMoments
import CFDLean.Exec.FV.HighOrderNative

/-! Lift bounded stencils into the same sample groups as the periodic reconstruction. -/

namespace CFDLean.Exec.FV.BoundedReconstruction

/-- Only geometric stencil preconditions are checked here. Limiters and state
admissibility are supplied by the caller. -/
inductive NormalLine where
  | muscl (stencil : LineStencil 2 1)
  | weno (stencil : LineStencil 5 2)

def NormalLine.prepare (weno : Bool) (widths : Array Rat) : Except String NormalLine :=
  if weno then
    (LineStencil.prepare 5 2 widths).elim (.error "invalid-bounded-weno-line") (pure ∘ .weno)
  else
    (LineStencil.prepare 2 1 widths).elim (.error "invalid-bounded-muscl-line") (pure ∘ .muscl)

def NormalLine.endpoints {α S : Type} [Scalar α] [∀ k, OfNat α k] [LT α] [DecidableLT α]
    (line : NormalLine) (coordinates : Components α S) (valid : α → Bool) (fromRat : Rat → α)
    (limit : α → α → α) (epsilon : α) (values : Array S) (cell : Nat) :
    Except String (S × S) := do
  let pairs ← (_root_.Vector.ofFn fun k : Fin coordinates.count => values.map (fun u =>
    coordinates.unpack u k)).mapM fun values =>
      (match line with
        | .muscl stencil => stencil.musclCell valid fromRat limit values cell
        | .weno stencil => stencil.wenoCell valid fromRat epsilon values cell).mapError fun i =>
          s!"invalid-normal-sample-{cell}-{i}"
  return (coordinates.materialize (coordinates.pack (fun k => (pairs.get k).1)),
    coordinates.materialize (coordinates.pack (fun k => (pairs.get k).2)))

/-- Freeze the evaluated fits once per line, prior to handling the state and flux. -/
inductive TransverseLine where
  | uniform (stencil : LineStencil 5 2)
  | graded (stencil : LineStencil 5 2) (fits : Array TransverseFits)

def TransverseLine.prepare (widths : Array Rat) : Except String TransverseLine := do
  let some stencil := LineStencil.prepare 5 2 widths | throw "invalid-transverse-line"
  let some width := widths[0]? | throw "empty-transverse-line"
  if widths.all (· == width) then
    return .uniform stencil
  let fits ← (Array.range widths.size).mapM stencil.transverseFits
  return .graded stencil fits

def TransverseLine.lift {α S : Type} [Scalar α] [∀ k, OfNat α k] [LT α] [DecidableLT α]
    {q : Nat} (line : TransverseLine) (coordinates : Components α S) (valid : α → Bool)
    (fromRat : Rat → α) (epsilon : α) (points : _root_.Vector α q) (values : Array S) (cell : Nat) :
    Except String (_root_.Vector S q) := do
  let polynomials ← (_root_.Vector.ofFn fun k : Fin coordinates.count => values.map (fun u =>
    coordinates.unpack u k)).mapM fun values => do
      match line with
      | .uniform stencil => stencil.uniformWenoTransverse valid fromRat epsilon values cell
      | .graded stencil fits =>
        let some fit := fits[cell]? | throw "missing-transverse-fit"
        stencil.gradedWenoTransverse fit valid fromRat epsilon values cell
  points.mapM fun x => do
    let values := polynomials.map fun (center, polynomial) => CartesianWeno.evaluate center polynomial x
    unless values.toArray.all valid do throw "nonfinite-transverse-value"
    return coordinates.materialize (coordinates.pack values.get)

end CFDLean.Exec.FV.BoundedReconstruction
