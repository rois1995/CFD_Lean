import CFDLean.Exec.FV.Contracts.LongHorizon.EulerLineReplay
import CFDLean.Exec.FV.Contracts.LongHorizon.BurgersLineReplay
import CFDLean.Exec.FV.Contracts.LongHorizon.CartesianReplay
import CFDLean.Exec.FV.Contracts.LongHorizon.NativeJournal
import CFDLean.Exec.FV.Contracts.LongHorizon.NativeShock
import CFDLean.Exec.FV.Contracts.LongHorizon.Precision
import CFDLean.Exec.FV.Contracts.LongHorizon.ShadowReplay
import CFDLean.Exec.FV.Contracts.LongHorizon.Characteristic

/-! Replay arithmetic from the decoded genesis for each attempted precision. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open Lean System Multidimensional CFDLean.Exec.E1.Interval

structure ReplayProgress where
  completed : Nat := 0
  exactTime : ℚ := 0
  maxWidth : ℚ := 0
  maxWeightedL1 : ℚ := 0
  maxComponentError : ℚ := 0
  maxCfl : ℚ := 0
  minDensity : Option ℚ := none
  minPressure : Option ℚ := none
  firstRefusal : Option ArithmeticRefusal := none
  maxBasisWidth : Option ℚ := none
  maxRestoredBasisWidth : Option ℚ := none
  milestones : Array Json := #[]
  witnesses : Array Json := #[]

private def minOption (left right : Option ℚ) : Option ℚ :=
  match left, right with
  | none, value | value, none => value
  | some a, some b => some (min a b)

private def maxOption (left right : Option ℚ) : Option ℚ :=
  match left, right with
  | none, value | value, none => value
  | some a, some b => some (max a b)

private def milestone (progress : ReplayProgress) (precision elapsed : Nat) : Json :=
  Json.mkObj [("prefix", toJson progress.completed), ("precision_bits", toJson precision),
    ("elapsed_attempt_milliseconds", toJson elapsed), ("exact_time", toJson (toString progress.exactTime)),
    ("max_width", toJson (toString progress.maxWidth)),
    ("weighted_l1_upper", toJson (toString progress.maxWeightedL1)),
    ("max_component_error_upper", toJson (toString progress.maxComponentError)),
    ("stage_cfl_upper", toJson (toString progress.maxCfl)),
    ("density_lower", toJson (progress.minDensity.map toString)),
    ("pressure_lower", toJson (progress.minPressure.map toString))]

private def includeSlot (progress : ReplayProgress) (slot : ArithmeticSlot) : ReplayProgress :=
  { progress with
    maxWidth := max progress.maxWidth slot.bounds.width
    maxWeightedL1 := max progress.maxWeightedL1 slot.bounds.weightedL1.upper
    maxComponentError := max progress.maxComponentError slot.bounds.componentError.upper
    minDensity := minOption progress.minDensity slot.densityLower
    minPressure := minOption progress.minPressure slot.pressureLower }

structure ArithmeticAttempt where
  progress : ReplayProgress
  checkpoint : Boundary
  elapsedMs : Nat
  precision : Nat
  restartedAt : Nat

def NativeBranchAudit := (Boundary → Segment → IO Unit) → IO Boundary

private def runArithmeticAttempt {State : Type} (spec : JournalSpec) (audit : NativeBranchAudit)
    (precision cells components : Nat)
    (begin : State × ReplayProgress)
    (pack : State → Except Failure Json)
    (check : State → ObservedStep → Except ArithmeticRefusal (ArithmeticStep State)) :
    IO (ArithmeticAttempt × (State × ReplayProgress)) := do
  let start ← IO.monoMsNow
  IO.eprintln (progressPosition spec "replay" "attempt-entry" begin.2.completed
    (if begin.2.completed == 0 then none else some 5) precision 0).compress
  let cursor ← IO.mkRef begin
  let lastComplete ← IO.mkRef begin
  let checkpoint ← audit fun boundary segment => do
    if segment.boundary.number ≤ begin.2.completed then return ()
    let (beginning, progress) ← cursor.get
    if progress.firstRefusal.isSome then return ()
    unless progress.completed == boundary.number do throw (IO.userError "segment-order")
    let mut shadow := beginning
    let mut current := progress
    for row in segment.rows do
      let record ← IO.ofExcept (NativeReplay.decodeStep components cells row)
      match check shadow record with
      | .error problem =>
        current := { current with firstRefusal := some problem }
        break
      | .ok accepted =>
        shadow := accepted.enclosure
        let next := { current with
          completed := current.completed + 1
          exactTime := current.exactTime + accepted.dt
          maxCfl := max current.maxCfl accepted.cflUpper
          maxBasisWidth := maxOption current.maxBasisWidth accepted.basisWidth
          maxRestoredBasisWidth := maxOption current.maxRestoredBasisWidth accepted.restoredBasisWidth }
        current := accepted.slots.foldl includeSlot next
        if [100, 1000, 10000].contains current.completed then
          let elapsed := (← IO.monoMsNow) - start
          current := { current with milestones := current.milestones.push (milestone current precision elapsed) }
    if current.firstRefusal.isNone then
      let boxes ← IO.ofExcept ((pack shadow).mapError fun _ => "invalid-enclosure")
      let witness := Json.mkObj [("prefix", toJson current.completed),
        ("native_segment_sha256", toJson segment.boundary.digest),
        ("exact_time", toJson (toString current.exactTime)),
        ("precision_bits", toJson precision), ("boxes", boxes)]
      current := { current with witnesses := current.witnesses.push witness }
      lastComplete.set (shadow, current)
    cursor.set (shadow, current)
    let elapsed := (← IO.monoMsNow) - start
    let (stage, slot) := match current.firstRefusal with
      | none => ("segment-checked", some 5)
      | some refusal => ("step-refused", refusal.slot)
    let position := progressPosition spec "replay" stage current.completed slot precision elapsed
    let metrics := milestone current precision elapsed
    let position := position.setObjVal! "metrics" metrics
    IO.eprintln (position.setObjVal! "reason" (toJson (current.firstRefusal.map (·.reason)))).compress
  unless begin.2.completed ≤ checkpoint.number do throw (IO.userError "segment-order")
  return (⟨(← cursor.get).2, checkpoint, (← IO.monoMsNow) - start, precision, begin.2.completed⟩,
    ← lastComplete.get)

private def classifyRun (refusal : Option ArithmeticRefusal) : String × UInt32 :=
  match refusal.map (·.kind) with
  | none => ("certified", 0)
  | some RefusalKind.invalid => ("invalid", 2)
  | some RefusalKind.numerical => ("refused", 1)
  | some RefusalKind.inconclusive => ("inconclusive", 3)
  | some RefusalKind.resource => ("resource-exhausted", 4)

private def refusalJson (completed : Nat) (refusal : ArithmeticRefusal) : Json :=
  Json.mkObj [("step", toJson (completed + 1)), ("slot", toJson refusal.slot), ("reason", toJson refusal.reason)]

private def attemptJson (attempt : ArithmeticAttempt) : Json :=
  let check := attempt.progress
  Json.mkObj [("precision_bits", toJson attempt.precision), ("accepted_prefix", toJson check.completed),
    ("milliseconds", toJson attempt.elapsedMs), ("restarted_at", toJson attempt.restartedAt),
    ("entry_enclosure", toJson (if attempt.restartedAt == 0 then "decoded-genesis" else "outward-promotion")),
    ("exact_time", toJson (toString check.exactTime)),
    ("first_refusal", toJson (check.firstRefusal.map (refusalJson check.completed)))]

private def replayStatus (run : JournalSpec) (attempt : ArithmeticAttempt)
    (preceding : Array ArithmeticAttempt) : IO (Json × UInt32) := do
  let checked := attempt.progress
  let checkpoint := attempt.checkpoint
  let requested := run.settings.steps
  unless checked.firstRefusal.isSome || checked.completed == checkpoint.number do
    throw (IO.userError "arithmetic-prefix-mismatch")
  unless checked.exactTime == (checked.completed : ℚ) * run.settings.exactDt do
    throw (IO.userError "clock-continuity")
  let complete := checkpoint.number == requested
  let (status, exitCode) := classifyRun checked.firstRefusal
  let status := if !complete && exitCode == 0 then "partial" else status
  let reason := if !complete && checked.firstRefusal.isNone then some "incomplete-run"
    else checked.firstRefusal.map (·.reason)
  let attempts := (preceding.push attempt).map attemptJson
  let header := run.header
  let native ← IO.ofExcept (header.getObjVal? "native")
  let method ← IO.ofExcept (native.getObjVal? "reconstruction")
  let method := if method == toJson "muscl" then toJson "muscl-vanleer" else method
  let report := Json.mkObj [
    ("schema_version", toJson (1 : Nat)), ("status", toJson status), ("reason", toJson reason),
    ("case_sha256", ← IO.ofExcept (header.getObjVal? "case_sha256")),
    ("executable_sha256", ← IO.ofExcept (header.getObjVal? "executable_sha256")),
    ("last_segment_sha256", toJson checkpoint.digest), ("requested_steps", toJson requested),
    ("recorded_prefix", toJson checkpoint.number), ("prefix", toJson checked.completed),
    ("exact_time", toJson (toString checked.exactTime)), ("actual_method", method),
    ("requested_method", method), ("fallback", .null), ("precision_bits", toJson attempt.precision),
    ("attempts", toJson attempts), ("milestones", toJson checked.milestones),
    ("enclosure_witnesses", if status == "certified" && run.settings.strategy == .direct
      then toJson checked.witnesses else .null),
    ("trace_data_bytes", toJson checkpoint.bytes),
    ("characteristic_width", toJson (checked.maxBasisWidth.map toString)),
    ("restored_characteristic_width", toJson (checked.maxRestoredBasisWidth.map toString)),
    ("first_refusal", toJson (checked.firstRefusal.map (refusalJson checked.completed))),
    ("first_stop", toJson (checked.firstRefusal.map fun refusal =>
      (progressPosition run "replay" "step-refused" checked.completed refusal.slot attempt.precision attempt.elapsedMs)
        |>.setObjVal! "metrics" (milestone checked attempt.precision attempt.elapsedMs))),
    ("max_width", toJson (toString checked.maxWidth)),
    ("weighted_l1_upper", toJson (toString checked.maxWeightedL1)),
    ("max_component_error_upper", toJson (toString checked.maxComponentError)),
    ("stage_cfl_upper", toJson (toString checked.maxCfl)),
    ("density_lower", toJson (checked.minDensity.map toString)),
    ("pressure_lower", toJson (checked.minPressure.map toString)),
    ("width_slack", toJson (toString (budgets.width - checked.maxWidth))),
    ("weighted_l1_slack", toJson (toString (budgets.weightedL1 - checked.maxWeightedL1))),
    ("component_error_slack", toJson (toString (componentLimit - checked.maxComponentError))),
    ("stage_cfl_slack", toJson (toString (1/2 - checked.maxCfl))),
    ("density_margin", toJson (checked.minDensity.map fun d => toString (d - eulerMargin))),
    ("pressure_margin", toJson (checked.minPressure.map fun d => toString (d - eulerMargin)))]
  return (addShockSummary run.settings.shockBenchmark checked.exactTime report, exitCode)

private def configNumber (native : Json) (name : String) : Except String ℚ :=
  (native.getObjVal? name).bind NativeReplay.rawWord |>.bind NativeReplay.floatValue

private def replayPrecisions {State : Nat → Type} (spec : JournalSpec) (audit : NativeBranchAudit)
    (reconstruction : CaseFile.Reconstruction) (cells components : Nat)
    (initial : (p : Nat) → Except String (State p))
    (promote : (oldPrecision newPrecision : Nat) → State oldPrecision → Except Failure (State newPrecision))
    (pack : (p : Nat) → State p → Except Failure Json)
    (check : (p : Nat) → State p → ObservedStep → Except ArithmeticRefusal (ArithmeticStep (State p))) :
    IO (Json × UInt32) := do
  let precisions := (precisionLadder reconstruction).dropWhile (· != spec.settings.initialPrecision)
  let mut previous : Array ArithmeticAttempt := #[]
  let mut carried : Option (Σ p, State p × ReplayProgress) := none
  for p in precisions do
    let genesis := IO.ofExcept (initial p)
    let begin ← match carried with
      | some ⟨oldPrecision, shadow, progress⟩ =>
        match promote oldPrecision p shadow with
        | .ok restored => pure (restored, progress)
        | .error _ => pure (← genesis, {})
      | none => pure (← genesis, {})
    let (attempt, last) ← runArithmeticAttempt spec audit p cells components begin (pack p) (check p)
    let (attempt, last) ←
      if begin.2.completed > 0 && attempt.progress.firstRefusal.any (·.kind == .inconclusive) then do
        previous := previous.push attempt
        runArithmeticAttempt spec audit p cells components (← genesis, {}) (pack p) (check p)
      else pure (attempt, last)
    if attempt.progress.firstRefusal.any (·.kind == .inconclusive) && p != precisions.getLast! then
      previous := previous.push attempt
      carried := if last.2.completed > 0 then some ⟨p, last⟩ else none
    else return ← replayStatus spec attempt previous
  throw (IO.userError "invalid-initial-precision")

private def promoteEulerLine {p : Nat} (precision : Nat)
    (state : Array (FV1D.EulerState (Eval p))) : Except Failure (Array (FV1D.EulerState (Eval precision))) :=
  state.mapM fun row => do
    let density ← promoteValue precision (row 0)
    let momentum ← promoteValue precision (row 1)
    let energy ← promoteValue precision (row 2)
    return FV1D.triple density momentum energy

private def promoteValues {p n : Nat} (precision : Nat) (state : _root_.Vector (Eval p) n) :
    Except Failure (_root_.Vector (Eval precision) n) := do
  let packed ← promoteFrame precision state.toArray
  (NativeReplay.fitSize n packed).mapError fun _ => .shape

private def promoteEulerCartesian {p n : Nat} (precision : Nat)
    (state : _root_.Vector (CartesianEuler.State (Eval p)) n) :
    Except Failure (_root_.Vector (CartesianEuler.State (Eval precision)) n) := do
  let packed ← state.toArray.mapM (promoteValues precision)
  (NativeReplay.fitSize n packed).mapError fun _ => .shape

private def serializeEnclosure {p : Nat} (values : Array (Eval p)) : Except Failure Json := do
  let interval ← collect values
  return toJson (interval.map fun box => [toString box.lower, toString box.upper])

private def lineWidth (native : Json) (cells : Nat) : IO ℚ := do
  let width : ℚ := 1 / cells
  let widths ← IO.ofExcept ((native.getObjVal? "width_words").bind Json.getArr?)
  let values ← IO.ofExcept (widths.mapM fun word => NativeReplay.rawWord word >>= NativeReplay.floatValue)
  unless cells ≥ 2 && values.size == cells && values.all (· == width) do
    throw (IO.userError "geometry")
  return width

private def resolvedReconstruction (native : Json) (method : String) : IO (CaseFile.Reconstruction × ℚ) :=
  match method with
  | "first-order" => pure (.firstOrder, 0)
  | "muscl" => pure (.muscl "vanleer", 0)
  | "weno-js5" => do
    let epsWord ← IO.ofExcept ((native.getObjVal? "weno_epsilon_word").bind NativeReplay.rawWord)
    let eps ← IO.ofExcept (NativeReplay.floatValue epsWord)
    unless 0 < eps do throw (IO.userError "invalid-regularization")
    pure (.weno epsWord, eps)
  | _ => throw (IO.userError "unsupported-route")

private def replayEulerLine (spec : JournalSpec) (audit : NativeBranchAudit) (native : Json)
    (cells : Nat) (method : String) : IO (Json × UInt32) := do
  let width ← lineWidth native cells
  let gamma ← IO.ofExcept (configNumber native "gamma_word")
  let (reconstruction, eps) ← resolvedReconstruction native method
  let method := match reconstruction with
    | .firstOrder => EulerLineMethod.firstOrder
    | .muscl _ => .vanLeer
    | .weno _ => .weno
  let config : EulerLineReplay := ⟨method, width, gamma, eps⟩
  let genesis ← IO.ofExcept (spec.header.getObjVal? "initial")
  replayPrecisions spec audit reconstruction cells 3
    (fun p => EulerLineReplay.initial (p := p) cells genesis) (fun _ q => promoteEulerLine q)
    (fun _ values => serializeEnclosure (packEuler values))
    (fun p => EulerLineReplay.check (p := p) config)

private def replayBurgersLine (spec : JournalSpec) (audit : NativeBranchAudit) (native : Json)
    (cells : Nat) (method : String) : IO (Json × UInt32) := do
  let width ← lineWidth native cells
  let (reconstruction, eps) ← resolvedReconstruction native method
  let config : BurgersLineReplay := ⟨reconstruction, width, eps⟩
  let genesis ← IO.ofExcept (spec.header.getObjVal? "initial")
  replayPrecisions spec audit reconstruction cells 1
    (fun p => BurgersLineReplay.initial (p := p) cells genesis) (fun _ q => promoteFrame q)
    (fun _ => serializeEnclosure)
    (fun p => BurgersLineReplay.check (p := p) config)

private def replayBurgersShadow (spec : JournalSpec) (audit : NativeBranchAudit) (native : Json)
    (cells : Nat) (method : String) : IO (Json × UInt32) := do
  unless method == "first-order" do throw (IO.userError "unsupported-shadow-scope")
  let _ ← lineWidth native cells
  let widthWords ← IO.ofExcept ((native.getObjVal? "width_words").bind Json.getArr?)
  let width ← IO.ofExcept (NativeReplay.rawWord widthWords[0]!)
  let initial ← IO.ofExcept ((spec.header.getObjVal? "initial").bind (NativeReplay.nativeRow 1))
  let p := spec.settings.initialPrecision
  let start ← IO.monoMsNow
  let rows ← IO.mkRef (#[] : Array ObservedStep)
  let checkpoint ← audit fun _ segment => do
    let localRows ← IO.ofExcept (segment.rows.mapM (NativeReplay.decodeStep 1 cells))
    rows.modify (· ++ localRows)
  let time ← IO.monoMsNow
  let replay := checkBurgersShadow p width initial (← rows.get)
  let (progress, metrics) := match replay with
    | .error problem => ({ firstRefusal := some problem }, Json.null)
    | .ok comparison =>
      let progress := comparison.steps.foldl (fun (previous : ReplayProgress) step =>
        step.slots.foldl includeSlot { previous with
          completed := previous.completed + 1
          exactTime := previous.exactTime + step.dt
          maxCfl := max previous.maxCfl step.cflUpper }) {}
      (progress, Json.mkObj [("terminal_radius", toJson (toString comparison.radius)),
        ("maximum_local_defect", toJson (toString comparison.maxDefect))])
  let final ← IO.monoMsNow
  let (report, code) ← replayStatus spec ⟨progress, checkpoint, final - start, p, 0⟩ #[]
  return ((report.setObjVal! "shadow" metrics).setObjVal! "native_audit_milliseconds" (toJson (time - start)), code)

private def compareBurgersShadow (spec : JournalSpec) (audit : NativeBranchAudit) (native : Json)
    (cells : Nat) (method : String) : IO (Json × UInt32) := do
  let (direct, directCode) ← replayBurgersLine spec audit native cells method
  let (shadow, shadowCode) ← replayBurgersShadow spec audit native cells method
  let code := max directCode shadowCode
  return (Json.mkObj [("schema_version", toJson (1 : Nat)), ("status", toJson "experimental"),
    ("strategy", toJson "direct-shadow-experiment"), ("guarantee_without_witness", toJson false),
    ("direct", direct), ("weighted_l1_shadow", shadow)], code)

private def compareEulerCharacteristic (spec : JournalSpec) (audit : NativeBranchAudit) (native : Json)
    (cells : Nat) (method : String) : IO (Json × UInt32) := do
  unless method == "first-order" do throw (IO.userError "unsupported-characteristic-scope")
  let width ← lineWidth native cells
  let gamma ← IO.ofExcept (configNumber native "gamma_word")
  let genesis ← IO.ofExcept (spec.header.getObjVal? "initial")
  let p := spec.settings.initialPrecision
  let initial ← IO.ofExcept (EulerLineReplay.initial (p := p) cells genesis)
  let config : EulerLineReplay := ⟨.firstOrder, width, gamma, 0⟩
  let (direct, directCode) ← replayEulerLine spec audit native cells method
  let (characteristic, characteristicCode) ← match initial.mapM (eulerCharacteristicBasis gamma) with
    | .error problem =>
      let checkpoint ← audit fun _ _ => pure ()
      replayStatus spec ⟨{ firstRefusal := some problem }, checkpoint, 0, p, 0⟩ #[]
    | .ok bases => do
      let (trial, _) ← runArithmeticAttempt spec audit p cells 3 (initial, {})
        (fun values => serializeEnclosure (packEuler values)) (checkEulerCharacteristic config bases)
      replayStatus spec trial #[]
  let code := max directCode characteristicCode
  return (Json.mkObj [("schema_version", toJson (1 : Nat)), ("status", toJson "experimental"),
    ("strategy", toJson "characteristic-experiment"), ("guarantee_without_witness", toJson false),
    ("scope", toJson "E1W-E coordinates with checked round trips of conservative interval stages"),
    ("direct", direct), ("characteristic", characteristic)], code)

private def squareGeometry (native : Json) (n : Nat) : IO Unit := do
  let dx ← IO.ofExcept (configNumber native "spacing_word")
  let shear ← IO.ofExcept (configNumber native "shear_word")
  unless dx == (1 : ℚ) / n && shear == 0 do throw (IO.userError "geometry")
  let entries (name : String) := IO.ofExcept ((native.getObjVal? name).bind Json.getArr?)
  let volumes ← entries "volume_words"
  let areas ← entries "area_words"
  let owners ← entries "face_owners"
  let neighbors ← entries "face_neighbors"
  let cellCount := n * n
  let faceCount := 2 * cellCount
  let decodeWord (word : Json) := NativeReplay.rawWord word >>= NativeReplay.floatValue
  unless volumes.size == cellCount && areas.size == faceCount && owners.size == faceCount &&
      neighbors.size == faceCount && volumes.all (fun value => (decodeWord value).toOption == some (dx * dx)) do
    throw (IO.userError "geometry")
  for face in List.finRange faceCount do
    let (axis, cell) := (PeriodicMesh2D.faceIndex n).symm face
    let owner := PeriodicMesh2D.cellIndex n cell
    let neighbor := PeriodicMesh2D.cellIndex n (PeriodicMesh2D.neighbor axis cell)
    let pair ← IO.ofExcept (areas[face.val]!.getArr? >>= fun words => words.mapM decodeWord)
    unless owners[face.val]! == toJson owner.val && neighbors[face.val]! == toJson neighbor.val &&
        pair == (if axis == 0 then #[dx, 0] else #[0, dx]) do
      throw (IO.userError "geometry")

private def replayCartesian (spec : JournalSpec) (audit : NativeBranchAudit) (native : Json)
    (n : Nat) (model method : String) : IO (Json × UInt32) := do
  if h : 2 ≤ n then
    unless n ≤ 8 do throw (IO.userError "geometry")
    squareGeometry native n
    let (reconstruction, eps) ← resolvedReconstruction native method
    let genesis ← IO.ofExcept (spec.header.getObjVal? "initial")
    match model with
    | "euler" =>
      let gamma ← IO.ofExcept (configNumber native "gamma_word")
      let method := match reconstruction with
        | .firstOrder => CartesianEuler.Method.firstOrder
        | .muscl _ => .vanLeer
        | .weno _ => .weno
      replayPrecisions spec audit reconstruction (n * n) 4
        (fun p => cartesianEulerInitial (p := p) (n * n) genesis) (fun _ q => promoteEulerCartesian q)
        (fun _ values => serializeEnclosure (packEulerCartesian values))
        (fun p => checkEulerCartesian (p := p) h method gamma eps)
    | "burgers" =>
      let method := match reconstruction with
        | .firstOrder => CartesianBurgers.Reconstruction.firstOrder
        | .muscl _ => .vanLeer
        | .weno _ => .weno
      replayPrecisions spec audit reconstruction (n * n) 1
        (fun p => cartesianBurgersInitial (p := p) (n * n) genesis) (fun _ q => promoteValues q)
        (fun _ values => serializeEnclosure values.toArray)
        (fun p => checkBurgersCartesian (p := p) h method eps)
    | _ => throw (IO.userError "unsupported-arithmetic-route")
  else throw (IO.userError "geometry")

def verifyArithmetic (spec : JournalSpec) (audit : NativeBranchAudit) : IO (Json × UInt32) := do
  let native ← IO.ofExcept (spec.header.getObjVal? "native")
  let str (field : String) := IO.ofExcept ((native.getObjVal? field).bind Json.getStr?)
  let driver ← str "driver"
  let model ← str "model"
  let method ← str "reconstruction"
  let cells ← IO.ofExcept ((native.getObjVal? "n").bind Json.getNat?)
  match spec.settings.strategy, driver, model with
  | .direct, "fv1d", "euler" => replayEulerLine spec audit native cells method
  | .direct, "fv1d", "burgers" => replayBurgersLine spec audit native cells method
  | .direct, "fv2d", _ => replayCartesian spec audit native cells model method
  | .weightedL1Shadow, "fv1d", "burgers" => do
    let (report, code) ← replayBurgersShadow spec audit native cells method
    return (report.setObjVal! "strategy" (toJson "weighted-l1-shadow"), code)
  | .directShadowExperiment, "fv1d", "burgers" => compareBurgersShadow spec audit native cells method
  | .characteristicExperiment, "fv1d", "euler" => compareEulerCharacteristic spec audit native cells method
  | _, _, _ => throw (IO.userError "unsupported-arithmetic-route")

end CFDLean.Exec.FV.Contracts.LongHorizon
