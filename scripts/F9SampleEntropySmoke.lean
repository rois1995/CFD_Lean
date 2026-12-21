import CFDLean.Exec.FV.Contracts.EulerBoundary.Diagnostics
import CFDLean.Exec.FV.BoundedReconstruction

open CFDLean CFDLean.Exec.FV
open CFDLean.Exec.FV.Contracts.EulerBoundary

def main : IO Unit := do
  let mean : CartesianEuler.State Float := #v[1.5, 0, 0, 2]
  let samples : Vector (CartesianEuler.State Float) 2 := #v[#v[1, 0, 0, 2], #v[2, 0, 0, 2]]
  let weights : Vector ℚ 2 := #v[1/2, 1/2]
  match nativeSampleEntropy 160 24 1.5 mean weights samples with
  | .error e => throw (IO.userError e.reason)
  | .ok observation =>
    match observation.deficit.result with
    | .error e => throw (IO.userError (reprStr e))
    | .ok interval => unless interval.lo > 0 do throw (IO.userError "expected positive Jensen deficit")
  let badWeights : Vector ℚ 2 := #v[1/2, 1/4]
  match nativeSampleEntropy 160 24 1.5 mean badWeights samples with
  | .error e => unless e.reason == "invalid-entropy-sample-weights" do throw (IO.userError e.reason)
  | .ok _ => throw (IO.userError "invalid weights accepted")
  let badSamples : Vector (CartesianEuler.State Float) 2 := #v[#v[1, 0, 0, 2], #v[2, 0, 0, 0]]
  match nativeSampleEntropy 160 24 1.5 mean weights badSamples with
  | .error e => unless e.reason == "inadmissible-entropy-sample" do throw (IO.userError e.reason)
  | .ok _ => throw (IO.userError "invalid sample accepted")
  let flux₁ : NumericalTransfer Nat Nat := fun _ l r => l + r
  let flux₂ : NumericalTransfer Nat Nat := fun _ l r => l * r
  let state : BoundaryTransfer Nat := .exterior 3
  let direct : BoundaryTransfer Nat := .prescribed 19
  unless state.evaluate flux₁ 1 4 == 7 && state.evaluate flux₂ 1 4 == 12 &&
      direct.evaluate flux₁ 1 4 == 19 && direct.evaluate flux₂ 1 4 == 19 do
    throw (IO.userError "boundary flux substitution changed the wrong transfer")
  let values := #[10, 20, 30, 40, 50]
  match BoundedReconstruction.wenoStencil (BoundedReconstruction.sample values (fun _ => none)) 0 with
  | .error i => unless i == -2 do throw (IO.userError "wrong missing bounded stencil index")
  | .ok _ => throw (IO.userError "bounded stencil silently wrapped")
  let auxiliary (i : Int) : Option Nat := if i == -2 then some 2 else if i == -1 then some 4 else none
  match BoundedReconstruction.wenoStencil (BoundedReconstruction.sample values auxiliary) 0 with
  | .ok s => unless s.farLeft == 2 && s.left == 4 && s.center == 10 && s.right == 20 && s.farRight == 30 do
      throw (IO.userError "bounded stencil read the wrong cells")
  | .error _ => throw (IO.userError "explicit boundary stencil refused")
  let unitWidths : Vector Rat 5 := #v[1, 1, 1, 1, 1]
  let gradedWidths : Vector Rat 5 := #v[1, 1/2, 3/2, 2, 1]
  for widths in [unitWidths, gradedWidths] do
    for (lo, hi) in [((-1 : Rat), 0), ((-2 : Rat), -1)] do
      let some checked := BoundedReconstruction.checkedExtensionWeights widths lo hi
        | throw (IO.userError "admissible extension refused")
      let altered := checked.val.set 0 (checked.val[0] + 1/16)
      if BoundedReconstruction.extensionMomentsMatch altered widths lo hi then
        throw (IO.userError "altered extension coefficient accepted")
  let degenerate : Vector Rat 2 := #v[0, 1]
  if (BoundedReconstruction.checkedExtensionWeights degenerate (-1) 0).isSome then
    throw (IO.userError "degenerate extension geometry accepted")
  let linearCellAverages : Array Rat := #[1/2, 3/2, 5/2, 7/2, 9/2]
  for (side, expected) in [(BoundedReconstruction.End.left, (-1/2 : Rat)),
                           (BoundedReconstruction.End.right, (11/2 : Rat))] do
    let some rule := BoundedReconstruction.endRule (count := 5) unitWidths.toArray side 1
      | throw (IO.userError "missing checked end rule")
    unless rule.apply id linearCellAverages == some expected do
      throw (IO.userError "end rule does not reproduce affine cell averages")
  for widths in [unitWidths, gradedWidths] do
    let edges := BoundedReconstruction.prefixEdges widths
    let averages := (Vector.ofFn fun i : Fin 5 => (edges[i.castSucc] + edges[i.succ]) / 2).toArray
    let some line := BoundedReconstruction.LineStencil.prepare 5 2 widths.toArray
      | throw (IO.userError "admissible bounded WENO geometry refused")
    for cell in List.finRange 5 do
      match line.wenoCell (fun _ => true) id (1/1000000 : Rat) averages cell.val with
      | .ok (left, right) =>
        unless left == edges[cell.castSucc] && right == edges[cell.succ] do
          throw (IO.userError "bounded WENO failed to reproduce an affine field")
      | .error i => throw (IO.userError s!"bounded WENO refused affine data at index {i}")
  let cast (q : Rat) : Float :=
    let magnitude := q.num.natAbs.toFloat / q.den.toFloat
    if q.num < 0 then -magnitude else magnitude
  for widths in [unitWidths, gradedWidths] do
    let edges := BoundedReconstruction.prefixEdges widths
    let averages := (Vector.ofFn fun i : Fin 5 => cast ((edges[i.castSucc] + edges[i.succ]) / 2)).toArray
    let some line := BoundedReconstruction.LineStencil.prepare 2 1 widths.toArray
      | throw (IO.userError "admissible bounded MUSCL geometry refused")
    let limiters : List Exec.Limiter := [.none, .minmod, .mc, .superbee, .vanLeer, .vanAlbada]
    for limiter in limiters do
      for cell in List.finRange 5 do
        match line.musclCell Float.isFinite cast (Exec.limiterSlope limiter) averages cell.val with
        | .ok (left, right) =>
          unless Float.abs (left - cast edges[cell.castSucc]) < 1e-12 &&
              Float.abs (right - cast edges[cell.succ]) < 1e-12 do
            throw (IO.userError "bounded MUSCL failed to reproduce an affine field")
        | .error i => throw (IO.userError s!"bounded MUSCL refused affine data at index {i}")
  IO.println "sample entropy, boundary substitution and exact stencil moment controls passed"
