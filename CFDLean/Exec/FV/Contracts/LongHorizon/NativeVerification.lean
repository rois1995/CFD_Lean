import CFDLean.Exec.FV.Contracts.LongHorizon.EulerLineReplay
import CFDLean.Exec.FV.Contracts.LongHorizon.BurgersLineReplay
import CFDLean.Exec.FV.Contracts.LongHorizon.CartesianReplay
import CFDLean.Exec.FV.Contracts.LongHorizon.NativeJournal
import CFDLean.Exec.FV.Contracts.LongHorizon.NativeShock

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

private def minOption (left right : Option ℚ) : Option ℚ :=
  match left, right with
  | none, value | value, none => value
  | some a, some b => some (min a b)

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

def NativeBranchAudit := (Boundary → Segment → IO Unit) → IO Boundary

def runArithmeticAttempt {State : Type} (audit : NativeBranchAudit) (precision cells components : Nat)
    (initial : State) (check : State → ObservedStep → Except ArithmeticRefusal (ArithmeticStep State)) :
    IO ArithmeticAttempt := do
  let start ← IO.monoMsNow
  let cursor ← IO.mkRef (initial, ({} : ReplayProgress))
  let checkpoint ← audit fun boundary segment => do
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
          maxCfl := max current.maxCfl accepted.cflUpper }
        current := accepted.slots.foldl includeSlot next
    cursor.set (shadow, current)
  return ⟨(← cursor.get).2, checkpoint, (← IO.monoMsNow) - start, precision⟩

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
    ("milliseconds", toJson attempt.elapsedMs), ("exact_time", toJson (toString check.exactTime)),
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
  let exitCode := if !complete && exitCode == 0 then 2 else exitCode
  let reason := if !complete && checked.firstRefusal.isNone then some "incomplete-run"
    else checked.firstRefusal.map (·.reason)
  let attempts := (preceding.push attempt).map attemptJson
  let header := run.header
  let native ← IO.ofExcept (header.getObjVal? "native")
  let method ← IO.ofExcept (native.getObjVal? "reconstruction")
  let report := Json.mkObj [
    ("schema_version", toJson (1 : Nat)), ("status", toJson status), ("reason", toJson reason),
    ("case_sha256", ← IO.ofExcept (header.getObjVal? "case_sha256")),
    ("executable_sha256", ← IO.ofExcept (header.getObjVal? "executable_sha256")),
    ("last_segment_sha256", toJson checkpoint.digest), ("requested_steps", toJson requested),
    ("recorded_prefix", toJson checkpoint.number), ("prefix", toJson checked.completed),
    ("exact_time", toJson (toString checked.exactTime)), ("actual_method", method),
    ("requested_method", method), ("fallback", .null), ("precision_bits", toJson attempt.precision),
    ("attempts", toJson attempts), ("first_refusal", toJson (checked.firstRefusal.map (refusalJson checked.completed))),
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

private def replayPrecisions (spec : JournalSpec) (reconstruction : CaseFile.Reconstruction)
    (attemptAt : Nat → IO ArithmeticAttempt) : IO (Json × UInt32) := do
  let precisions := (precisionLadder reconstruction).dropWhile (· != spec.settings.initialPrecision)
  let mut previous : Array ArithmeticAttempt := #[]
  for p in precisions do
    let attempt ← attemptAt p
    if attempt.progress.firstRefusal.any (·.kind == .inconclusive) &&
        p != precisions.getLast! then
      previous := previous.push attempt
    else return ← replayStatus spec attempt previous
  throw (IO.userError "invalid-initial-precision")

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
  replayPrecisions spec reconstruction fun p => do
    let initial ← IO.ofExcept (EulerLineReplay.initial (p := p) cells genesis)
    runArithmeticAttempt audit p cells 3 initial (EulerLineReplay.check config)

private def replayBurgersLine (spec : JournalSpec) (audit : NativeBranchAudit) (native : Json)
    (cells : Nat) (method : String) : IO (Json × UInt32) := do
  let width ← lineWidth native cells
  let (reconstruction, eps) ← resolvedReconstruction native method
  let config : BurgersLineReplay := ⟨reconstruction, width, eps⟩
  let genesis ← IO.ofExcept (spec.header.getObjVal? "initial")
  replayPrecisions spec reconstruction fun p => do
    let initial ← IO.ofExcept (BurgersLineReplay.initial (p := p) cells genesis)
    runArithmeticAttempt audit p cells 1 initial (BurgersLineReplay.check config)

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
      replayPrecisions spec reconstruction fun p => do
        let initial ← IO.ofExcept (cartesianEulerInitial (p := p) (n * n) genesis)
        runArithmeticAttempt audit p (n * n) 4 initial (checkEulerCartesian h method gamma eps)
    | "burgers" =>
      let method := match reconstruction with
        | .firstOrder => CartesianBurgers.Reconstruction.firstOrder
        | .muscl _ => .vanLeer
        | .weno _ => .weno
      replayPrecisions spec reconstruction fun p => do
        let initial ← IO.ofExcept (cartesianBurgersInitial (p := p) (n * n) genesis)
        runArithmeticAttempt audit p (n * n) 1 initial (checkBurgersCartesian h method eps)
    | _ => throw (IO.userError "unsupported-arithmetic-route")
  else throw (IO.userError "geometry")

def verifyArithmetic (spec : JournalSpec) (audit : NativeBranchAudit) : IO (Json × UInt32) := do
  let native ← IO.ofExcept (spec.header.getObjVal? "native")
  let str (field : String) := IO.ofExcept ((native.getObjVal? field).bind Json.getStr?)
  let driver ← str "driver"
  let model ← str "model"
  let method ← str "reconstruction"
  let cells ← IO.ofExcept ((native.getObjVal? "n").bind Json.getNat?)
  unless spec.settings.strategy == .direct do
    throw (IO.userError "unsupported-arithmetic-route")
  match driver, model with
  | "fv1d", "euler" => replayEulerLine spec audit native cells method
  | "fv1d", "burgers" => replayBurgersLine spec audit native cells method
  | "fv2d", _ => replayCartesian spec audit native cells model method
  | _, _ => throw (IO.userError "unsupported-arithmetic-route")

end CFDLean.Exec.FV.Contracts.LongHorizon
