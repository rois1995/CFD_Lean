import CFDLean.Exec.FV.Contracts.EulerBoundary.Diagnostics
import CFDLean.Exec.FV.BoundedReconstruction
import CFDLean.Exec.FV.AffineChart
import CFDLean.Exec.FV.TransverseMoments

open CFDLean CFDLean.Exec.FV
open CFDLean.Exec.FV.Contracts.EulerBoundary

def main : IO Unit := do
  let mean : CartesianEuler.State Float := #v[1.5, 0, 0, 2]
  let samples : _root_.Vector (CartesianEuler.State Float) 2 := #v[#v[1, 0, 0, 2], #v[2, 0, 0, 2]]
  let weights : _root_.Vector ℚ 2 := #v[1/2, 1/2]
  match nativeSampleEntropy 160 24 1.5 mean weights samples with
  | .error e => throw (IO.userError e.reason)
  | .ok observation =>
    match observation.deficit.result with
    | .error e => throw (IO.userError (reprStr e))
    | .ok interval => unless interval.lo > 0 do throw (IO.userError "expected positive Jensen deficit")
  let face (owner neighbor : Nat) : HighOrderNative.Face Unit :=
    ⟨owner, neighbor, 0, ()⟩
  let lines (cell : Nat) : Array HighOrderNative.Line :=
    if cell == 0 then #[⟨1, 0, 0⟩] else #[⟨0, 1, 0⟩]
  let layout : HighOrderNative.Layout Unit :=
    ⟨fun _ => 1, #[face 0 1, face 1 0], lines, #[1], false⟩
  let coordinates : Components Float (CartesianEuler.State Float) := ⟨4, _root_.Vector.ofFn, _root_.Vector.get⟩
  let policy : HighOrderNative.Policy (CartesianEuler.State Float) :=
    { finite := fun s => s.toArray.all Float.isFinite, valid := admissibleFloat 1.5 }
  let raw := #[#[(samples[1], samples[0])], #[(samples[1], samples[0])]]
  let rate (_ : Unit) (_ _ : CartesianEuler.State Float) : Float := 1
  let integrate (_ : Unit) (pair : Nat → CartesianEuler.State Float × CartesianEuler.State Float) :=
    (pair 0).1
  let advance (_ : Float) (transfers : Array (CartesianEuler.State Float)) := transfers
  let stageWithSamples := HighOrderNative.prepareWithSamples layout coordinates policy rate integrate
    #[mean, mean] raw none (fun _ _ _ => mean) advance
  let stage := HighOrderNative.prepare layout coordinates policy rate integrate
    #[mean, mean] raw none (fun _ _ _ => mean) advance
  match stageWithSamples, stage with
  | .ok (observed, traces), .ok plain =>
    unless traces.size == 2 && observed.rate == plain.rate &&
        (observed.forward 0.125).map _root_.Vector.toArray == (plain.forward 0.125).map _root_.Vector.toArray do
      throw (IO.userError "sample capture changed the prepared transfer")
    let some record := traces[0]? | throw (IO.userError "missing sample record")
    match recordedSampleEntropy 160 24 1.5 record.mean #[1/2, 1/2] record.selected with
    | .error e => throw (IO.userError e.reason)
    | .ok recorded =>
      match recorded.deficit.result with
      | .error e => throw (IO.userError (reprStr e))
      | .ok interval => unless interval.lo > 0 do throw (IO.userError "missing recorded Jensen deficit")
  | _, _ => throw (IO.userError "sample preparation failed")
  let badWeights : _root_.Vector ℚ 2 := #v[1/2, 1/4]
  match nativeSampleEntropy 160 24 1.5 mean badWeights samples with
  | .error e => unless e.reason == "invalid-entropy-sample-weights" do throw (IO.userError e.reason)
  | .ok _ => throw (IO.userError "invalid weights accepted")
  let badSamples : _root_.Vector (CartesianEuler.State Float) 2 := #v[#v[1, 0, 0, 2], #v[2, 0, 0, 0]]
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
  let unitWidths : _root_.Vector Rat 5 := #v[1, 1, 1, 1, 1]
  let gradedWidths : _root_.Vector Rat 5 := #v[1, 1/2, 3/2, 2, 1]
  for widths in [unitWidths, gradedWidths] do
    for (lo, hi) in [((-1 : Rat), 0), ((-2 : Rat), -1)] do
      let some checked := BoundedReconstruction.checkedExtensionWeights widths lo hi
        | throw (IO.userError "admissible extension refused")
      let altered := checked.val.set 0 (checked.val[0] + 1/16)
      if BoundedReconstruction.extensionMomentsMatch altered widths lo hi then
        throw (IO.userError "altered extension coefficient accepted")
  let degenerate : _root_.Vector Rat 2 := #v[0, 1]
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
    let averages := (_root_.Vector.ofFn fun i : Fin 5 => (edges[i.castSucc] + edges[i.succ]) / 2).toArray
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
    let averages := (_root_.Vector.ofFn fun i : Fin 5 => cast ((edges[i.castSucc] + edges[i.succ]) / 2)).toArray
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
  let some uniformLine := BoundedReconstruction.LineStencil.prepare 5 2 unitWidths.toArray
    | throw (IO.userError "admissible transverse line refused")
  let affine := linearCellAverages.map cast
  for cell in List.finRange 5 do
    match uniformLine.uniformWenoTransverse Float.isFinite cast 1e-6 affine cell.val with
    | .error reason => throw (IO.userError reason)
    | .ok (center, p) =>
      unless Float.abs (CartesianWeno.evaluate center p (-0.5) - cell.val.toFloat) < 1e-12 &&
          Float.abs (CartesianWeno.evaluate center p 0.5 - (cell.val + 1).toFloat) < 1e-12 do
        throw (IO.userError "bounded transverse WENO failed to reproduce an affine field")
  let some gradedLine := BoundedReconstruction.LineStencil.prepare 5 2 gradedWidths.toArray
    | throw (IO.userError "admissible graded line refused")
  match gradedLine.uniformWenoTransverse Float.isFinite cast 1e-6 affine 0 with
  | .error reason => unless reason == "transverse-widths-not-uniform" do throw (IO.userError reason)
  | .ok _ => throw (IO.userError "uniform transverse operator accepted graded geometry")
  let w : GradedWeno.Stencil Rat := ⟨1, 1/2, 3/2, 2, 1⟩
  let some fits := BoundedReconstruction.TransverseFits.prepare w
    | throw (IO.userError "admissible transverse moment system refused")
  let normalized : _root_.Vector Rat 6 := #v[-3/2, -5/6, -1/2, 1/2, 11/6, 5/2]
  let quartic := BoundedReconstruction.lineMoments normalized 4
  let polynomial := BoundedReconstruction.applyPolynomialWeights fits.optimal id quartic[2] quartic
  unless polynomial == #v[0, 0, 0, 1] do
    throw (IO.userError "graded transverse moments failed to reproduce a quartic")
  let badWeights := fits.optimal.set 3 (fits.optimal[3].set 0 (fits.optimal[3][0] + 1/32))
  if BoundedReconstruction.polynomialMomentsMatch badWeights normalized then
    throw (IO.userError "altered transverse moment accepted")
  if (BoundedReconstruction.TransverseFits.prepare ⟨1, 0, 1, 1, 1⟩).isSome then
    throw (IO.userError "degenerate transverse stencil accepted")
  let quad (shear i j : Rat) : _root_.Vector (Rat × Rat) 4 :=
    let p (x y : Rat) := (x + shear*y, y)
    #v[p i j, p (i+1) j, p (i+1) (j+1), p i (j+1)]
  for shear in [(0 : Rat), 1/2] do
    let quads := #[quad shear 1 1, quad shear 0 0, quad shear 1 0, quad shear 0 1]
    let some inferred := inferAffineChart quads | throw (IO.userError "valid affine chart refused")
    let chart := inferred.val
    unless chart.shear == shear &&
        chart.line .alongColumns 0 == some #[(1, 1), (2, 1)] &&
        chart.line .alongRows 0 == some #[(1, 1), (3, 1)] do
      throw (IO.userError "affine chart does not retain original cell indices")
    if (inferAffineChart (quads.set! 3 quads[0]!)).isSome then
      throw (IO.userError "duplicate chart cell accepted")
    let altered := quads[0]!.set 2 (3, 3)
    if (inferAffineChart (quads.set! 0 altered)).isSome then
      throw (IO.userError "non-affine chart accepted")
  IO.println "sample entropy, boundary substitution and exact stencil moment controls passed"
