import CFDLean.Exec.FV.Contracts.EulerBoundary.Diagnostics
import CFDLean.Exec.FV.BoundedReconstruction
import CFDLean.Exec.FV.AffineChart
import CFDLean.Exec.FV.TransverseMoments
import CFDLean.Exec.FV.Contracts.EulerHO.Options
import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalStage

open CFDLean CFDLean.Exec.FV
open CFDLean.Exec.FV.Contracts.EulerBoundary

private def expect {α : Type} (value : Except String α) : IO α :=
  IO.ofExcept (value.mapError IO.userError)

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
    let some line := BoundedReconstruction.MUSCLLine.prepare widths.toArray
      | throw (IO.userError "admissible bounded MUSCL geometry refused")
    let limiters : List Exec.Limiter := [.none, .minmod, .mc, .superbee, .vanLeer, .vanAlbada]
    for limiter in limiters do
      for cell in List.finRange 5 do
        match line.stencil.musclCell Float.isFinite cast (Exec.limiterSlope limiter) averages cell.val with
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
  let gradedEdges := BoundedReconstruction.prefixEdges gradedWidths
  let gradedAffine := (_root_.Vector.ofFn fun i : Fin 5 =>
    cast ((gradedEdges[i.castSucc] + gradedEdges[i.succ]) / 2)).toArray
  for cell in List.finRange 5 do
    let fit ← (gradedLine.transverseFits cell.val).mapError IO.userError |> IO.ofExcept
    let (center, p) ← expect (gradedLine.gradedWenoTransverse fit Float.isFinite cast 1e-6 gradedAffine cell.val)
    unless Float.abs (CartesianWeno.evaluate center p (-0.5) - cast gradedEdges[cell.castSucc]) < 1e-12 &&
        Float.abs (CartesianWeno.evaluate center p 0.5 - cast gradedEdges[cell.succ]) < 1e-12 do
      throw (IO.userError "graded transverse WENO failed to reproduce an affine field")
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
    let tensor ← (BoundedReconstruction.TensorLift.prepare chart false).mapError IO.userError |> IO.ofExcept
    unless tensor.columns.indices == #[#[1, 2], #[3, 0]] && tensor.rows.indices == #[#[1, 3], #[2, 0]] do
      throw (IO.userError "indexed lines do not retain the original shuffled cell indices")
    unless chart.interiorSide 1 2 (1, -shear) == some (.alongColumns, true) &&
        chart.interiorSide 2 1 (-1, shear) == some (.alongColumns, false) &&
        chart.boundarySide 2 (1, -shear) == some (.alongColumns, true) &&
        (chart.boundarySide 1 (1, -shear)).isNone &&
        (chart.interiorSide 1 3 (1, -shear)).isNone &&
        (chart.interiorSide 1 2 (1, -shear + 1/16)).isNone do
      throw (IO.userError "tensor incidence did not bind the correct oriented side")
    if (inferAffineChart (quads.set! 3 quads[0]!)).isSome then
      throw (IO.userError "duplicate chart cell accepted")
    let altered := quads[0]!.set 2 (3, 3)
    if (inferAffineChart (quads.set! 0 altered)).isSome then
      throw (IO.userError "non-affine chart accepted")
  let vertices := (Array.range 25).map fun i =>
    let x := i % 5
    let y := i / 5
    let point (s t : Rat) := (s + t/2, t)
    #v[point gradedEdges[x]! gradedEdges[y]!, point gradedEdges[x+1]! gradedEdges[y]!,
      point gradedEdges[x+1]! gradedEdges[y+1]!, point gradedEdges[x]! gradedEdges[y+1]!]
  let some chart := inferAffineChart vertices | throw (IO.userError "graded sheared chart refused")
  let tensor ← (BoundedReconstruction.TensorLift.prepare chart.val true).mapError IO.userError |> IO.ofExcept
  let affineField (x y : Float) := 1 + x + 2*y
  let averages := vertices.map fun v =>
    affineField (cast ((v[0].1 + v[2].1) / 2)) (cast ((v[0].2 + v[2].2) / 2))
  let scalar : Components Float Float := ⟨1, (· 0), fun x _ => x⟩
  let points : _root_.Vector Float 3 := #v[-0.25, 0, 0.25]
  for axis in [ChartAxis.alongColumns, ChartAxis.alongRows] do
    let groups ← expect (tensor.samples axis scalar cast (fun l _ => l) 1e-6 points averages)
    for i in [:vertices.size] do
      for q in List.finRange 3 do
        let some low := chart.val.facePoint cast i axis false points[q] | throw (IO.userError "missing face point")
        let some high := chart.val.facePoint cast i axis true points[q] | throw (IO.userError "missing face point")
        let expectedLeft := affineField low.1 low.2
        let expectedRight := affineField high.1 high.2
        let sample := (groups[i]!).get q
        unless Float.abs (sample.left - expectedLeft) < 1e-11 &&
            Float.abs (sample.right - expectedRight) < 1e-11 &&
            sample.middle.any (fun m => Float.abs (m - (expectedLeft+expectedRight)/2) < 1e-11) do
          throw (IO.userError "graded sheared reconstruction lost affine samples")
  for (input, expected) in [
      (r#"{"evidence":"empirical","boundary_condition":{"kind":"euler-physical-v1"}}"#, false),
      (r#"{"evidence":"certified","measurement":{},"boundary_condition":{"kind":"euler-physical-v1"}}"#, false),
      (r#"{"boundary_condition":{"kind":"euler-physical-v2"}}"#, true),
      (r#"{"evidence":{}}"#, true), (r#"{"scheme":{"correction":null}}"#, true), ("{", false)] do
    unless Contracts.EulerHO.stageCaseSelected input == expected do
      throw (IO.userError "F9 selector confused a new or historical case")
  let conflicting ← expect (Lean.Json.parse r#"
    {"reconstruction":"weno-js5","correction":"epo","invariant_domain":{"mode":"check"}}
    "#)
  match Contracts.EulerHO.decodeSchemeOptions conflicting with
  | .error "incompatible-correction-modes" => pure ()
  | _ => throw (IO.userError "conflicting correction selectors were accepted")
  let physical ← expect (Lean.Json.parse r#"
    {"schema_version":1,"model":{"name":"euler","gamma":1.5},
     "mesh":{"kind":"bounded-1d","left":0,"right":1,"cells":8,"patches":["wall","open"]},
     "initial_condition":{"fields":{"rho":1,"p":1,"vx":0}},
     "boundary_condition":{"kind":"euler-physical-v1","patches":[
       {"name":"wall","kind":"slip-wall","realization":"pressure"},
       {"name":"open","kind":"far-field","fields":{"rho":1,"p":1,"vx":0}}]},
     "scheme":{"reconstruction":"first-order","flux":"rusanov"},
     "time":{"policy":"fixed","integrator":"ssprk3","dt":0.0009765625,"steps":1,"cfl_max":0.45}}
    "#)
  let c ← (decodePhysical 1 physical).mapError IO.userError |> IO.ofExcept
  let widths := c.mesh.exact.volume.toArray
  let line ← (BoundedReconstruction.NormalLine.prepare true widths).mapError IO.userError |> IO.ofExcept
  let sites ← (Contracts.EulerHO.PhysicalSites.line c.mesh).mapError IO.userError |> IO.ofExcept
  let Decidable.isTrue hasFirst := (inferInstance : Decidable (0 < c.mesh.cells))
    | throw (IO.userError "empty physical fixture")
  let u := c.initial.set 0 #v[1.125, 0, 0, 2] hasFirst
  let lift := Contracts.EulerHO.liftLineSamples line (fun l _ => l) 1e-6
  let select (model : Contracts.EulerHO.FaceModel) :
      Contracts.EulerHO.FaceSelector Bool :=
    fun area left right => .ok (model.speed area left right, true)
  let prepare := Contracts.EulerHO.preparePhysicalFaces c.config sites lift select Contracts.EulerHO.integratePoint
  let (out, visits) ← expect ((nativeStepWith c.config prepare Contracts.EulerHO.IntegratedFace.access
    Contracts.EulerHO.IntegratedFace.access 0 c.dt c.cflMax c.method.tableau u).mapError (·.problem.reason))
  unless out.toArray.map (·.toArray) != u.toArray.map (·.toArray) do
    throw (IO.userError "physical high-order stage did not update the nonconstant input")
  let mut forwards := 0
  for visit in visits do
    if let .forward stage := visit then
      forwards := forwards + 1
      unless stage.outside.toArray.size == 2 do throw (IO.userError "wrong physical boundary count")
      let some wall := stage.outside.toArray[0]? | throw (IO.userError "missing pressure wall")
      let some far := stage.outside.toArray[1]? | throw (IO.userError "missing far field")
      unless wall.nodes[0].selection.isNone && wall.transfer[0] == 0 &&
          wall.transfer[3] == 0 && far.nodes[0].selection == some true do
        throw (IO.userError "physical stage dispatched a direct transfer as a state pair")
  unless forwards == 3 do throw (IO.userError "physical stage missed an SSPRK3 visit")
  let invalidLift (states : Cells Float c.mesh.cells) := do
    let traces ← lift states
    let tamper := traces.columns.modify 0 (·.map (fun line =>
      { line with middle := some #v[1, 0, 0, 0] }))
    return { traces with columns := tamper }
  let invalidPrepare := Contracts.EulerHO.preparePhysicalFaces c.config sites invalidLift select
    Contracts.EulerHO.integratePoint
  match nativeStepWith c.config invalidPrepare Contracts.EulerHO.IntegratedFace.access
      Contracts.EulerHO.IntegratedFace.access 0 c.dt c.cflMax c.method.tableau u with
  | .error e => unless e.label == 0 && (e.problem.reason.splitOn "interior node").length > 1 do
      throw (IO.userError e.problem.reason)
  | .ok _ => throw (IO.userError "the physical stage accepted an invalid interior Lobatto node")
  IO.println "sample entropy, boundary substitution and exact stencil moment controls passed"

#guard (BoundedReconstruction.MUSCLLine.prepare #[1]).isNone
#guard (BoundedReconstruction.MUSCLLine.prepare #[1, 2]).map (·.order) == some 2
#guard (BoundedReconstruction.MUSCLLine.prepare #[1, 1, 1]).map
  (fun plan => plan.stencil.left[0].coefficients.toArray) == some #[3, -3, 1]
#guard (BoundedReconstruction.MUSCLLine.prepare #[4, 2, 1]).map
  (fun plan => plan.stencil.left[0].coefficients.toArray) == some #[89/21, -148/21, 80/21]
