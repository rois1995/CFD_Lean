import CFDLean.Exec.E1.RestartSoundness

open CFDLean.Exec.E1.Restart
open CFDLean.Exec.E1
open CFDLean.Exec.E1.Interval (Method)

def observeTrace (method : Method) (dx : Float) (initial : Array Float)
    (timesteps : Array Float) : Array Record := Id.run do
  let mut old := initial
  let mut trace := #[]
  for dt in timesteps do
    let stages := sharedNativeStages method dx dt old
    trace := trace.push ⟨dt, stages⟩
    old := stages.back!
  return trace

def expectError {α : Type} (outcome : Except Rejection α) (reason : Failure)
    (k : Nat) : IO Unit := do
  match outcome with
  | .error e =>
    unless e = ⟨reason, k⟩ do
      throw (IO.userError s!"expected {repr reason}@{k}, got {repr e}")
    IO.println s!"control-rejection {reprStr reason} {k}"
  | .ok _ => throw (IO.userError s!"expected {repr reason}@{k}, got acceptance")

def runCheck (method : Method) (dx : Float) (budget : Rat) (u : Array Float)
    (steps : Array Record) :=
  checkShared method dx budget steps.size SSPRK3.coefficientWords u steps

def printPrefixes (label : String) (rows : List Prefix) : IO Unit := do
  for p in rows do
    IO.println s!"prefix {label} {p.weighted} {p.perCell} {p.defect}"

def printRecords (label : String) (records : List Record) : IO Unit := do
  for record in records do
    let stages := (stageWords record.stages).toList.flatMap (·.toList)
    let words := String.intercalate " " ((record.dt.toBits :: stages).map toString)
    IO.println s!"record {label} {words}"

def controls : IO Unit := do
  let budget : Rat := 1/2^38
  for (label, method) in [("fe", Method.forwardEuler), ("ssprk3", .ssprk3)] do
    let u : Array Float := #[1, 2, 0]
    let low := observeTrace method 3 u #[0.25, 0.125]
    match runCheck method 3 budget u low with
    | .error e => throw (IO.userError s!"shared-box case failed: {repr e}")
    | .ok r =>
      unless r.reports.length = 2 && r.reports.head!.weighted > 0 do
        throw (IO.userError "the short case must report two prefixes and a positive defect")
      unless (runCheck method 3 r.reports.getLast!.weighted u low).isOk do
        throw (IO.userError "exact budget equality should accept")
      printPrefixes s!"short-{label}" r.reports
      printRecords s!"short-{label}" low.toList
    expectError (runCheck method 3 0 u low) .errorBudget 1
    expectError (checkShared method 3 budget 1 SSPRK3.coefficientWords u low) .shape 0
    expectError (checkShared method 3 budget 4097 SSPRK3.coefficientWords u low) .resourceLimit 0
    let first := low[0]!
    let edited := first.stages.set! 0 (first.stages[0]!.set! 0 42)
    expectError (runCheck method 3 budget u #[{ first with stages := edited }]) .wordBinding 1
    let nonfinite := first.stages.set! 0 (first.stages[0]!.set! 0 (Float.ofBits 0x7ff0000000000000))
    expectError (runCheck method 3 budget u #[{ first with stages := nonfinite }]) .nonfinite 1
    expectError (runCheck method 3 budget u #[{ first with stages := first.stages.set! 0 #[] }]) .shape 1
    expectError (runCheck method 3 budget u #[{ first with dt := -0.25 }]) .invalidParameters 1
    if method = .ssprk3 then
      expectError (checkShared method 3 budget 2 (SSPRK3.coefficientWords.set! 2 0) u low) .coefficientWords 0

    let square : Array Float := #[1, 1, -1, -1]
    let mixed := observeTrace method 1 square #[0.5, 0.25]
    match runCheck method 1 budget square mixed with
    | .error e => throw (IO.userError s!"mixed-CFL case failed: {repr e}")
    | .ok r =>
      printPrefixes s!"mixed-{label}" r.reports
      printRecords s!"mixed-{label}" mixed.toList
    if method = .forwardEuler then
      unless stageWords mixed[0]!.stages = stageWords #[#[0.5, 0.5, -0.5, -0.5]] do
        throw (IO.userError "unexpected exact square-wave FE step")
    let dt := Float.ofBits 0x3fe0000000000001
    expectError (runCheck method 1 budget square (observeTrace method 1 square #[dt])) .cflCap 1
    let rough : Array Float := #[-1, 2, -1]
    expectError (runCheck method 1 budget rough (observeTrace method 1 rough #[0.25]))
      (.contractionGuard 1 .failsAtCenter) 1
    for n in [1, 2] do
      let plateau : Array Float := Array.replicate n 1
      let records := observeTrace method 1 plateau #[0.5]
      match runCheck method 1 0 plateau records with
      | .error e => throw (IO.userError s!"plateau rejected: {repr e}")
      | .ok r => unless r.reports == [⟨0, 0, 0⟩] do throw (IO.userError "plateau has a defect")
  let lo := view 3 (#[-1, 7/4, -1] : Array ℚ)
  let hi := view 3 (#[-1, 2, -1] : Array ℚ)
  let loNext := view 3 (sharedRatEuler 1 (1/4) lo)
  let hiNext := view 3 (sharedRatEuler 1 (1/4) hi)
  unless loNext 1 = 35/64 && hiNext 1 = 1/2 &&
      ratDistance loNext hiNext > ratDistance lo hi do
    throw (IO.userError "the half-CFL counterexample must expand L¹")
  let negZero := Float.ofBits 0x8000000000000000
  match runCheck .forwardEuler 1 0 #[negZero] #[⟨0, #[#[negZero]]⟩] with
  | .ok r => unless r.reports == [⟨0, 0, 0⟩] do throw (IO.userError "zero has a defect")
  | .error e => throw (IO.userError s!"signed-zero trace rejected: {repr e}")
  expectError (runCheck .forwardEuler 1 0 #[negZero] #[⟨0, #[#[0]]⟩]) .wordBinding 1
  match stageGuard 1 (1/2) (by norm_num) (by norm_num) (fun _ : Fin 256 => 1) 1 2 with
  | .error (.contractionGuard 2 .radiusSensitive) => IO.println "control-stage 2 radius-sensitive"
  | _ => throw (IO.userError "expected a radius-sensitive rejection at the second FE stage")
  IO.println "exact controls passed"

def replay (name : String) (dx dt : Float) (u : Array Float) (method : Method)
    (label : String) : IO Unit := do
  let budget : Rat := 1/2^38
  let records := observeTrace method dx u (Array.replicate 1000 dt)
  let started ← IO.monoNanosNow
  let result := runCheck method dx budget u records
  let elapsed := (← IO.monoNanosNow) - started
  if elapsed ≥ 60000000000 then throw (IO.userError s!"checker exceeded time limit: {name}-{label}")
  if name = "rough" then
    expectError result (.contractionGuard 1 .failsAtCenter) 1
    IO.println s!"gate {name}-{label} rejected contraction-guard 1 0 {elapsed}"
    printRecords s!"{name}-{label}" [records[0]!]
  else if name = "cfl-cap" then
    expectError result .cflCap 1
    IO.println s!"gate {name}-{label} rejected cfl-cap 1 0 {elapsed}"
    printRecords s!"{name}-{label}" [records[0]!]
  else
    match result with
    | .error e => throw (IO.userError s!"{name}-{label} rejected: {repr e}")
    | .ok r =>
      unless r.reports.length = 1000 do throw (IO.userError "incomplete acceptance")
      for p in r.reports do
        unless p.weighted ≤ budget && p.perCell = p.weighted / r.dx do
          throw (IO.userError "invalid weighted or per-cell result")
      let p := r.reports.getLast!
      IO.println s!"gate {name}-{label} accepted 1000 {p.weighted} {p.perCell} {elapsed}"
      printPrefixes s!"{name}-{label}" r.reports
      printRecords s!"{name}-{label}" records.toList

def word (s : String) : IO Float := do
  let some w := s.toNat? | throw (IO.userError s!"invalid word: {s}")
  unless w < 2^64 do throw (IO.userError "word out of range")
  return Float.ofBits w.toUInt64

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "usage: e1SharedWBReplay FIXTURE_WORDS")
  controls
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty)
  let cases ← lines.mapM fun line => do
    let name :: dx :: dt :: words := line.splitOn " " | throw (IO.userError "invalid fixture")
    unless words.length = 64 do throw (IO.userError "expected 64 cells")
    return (name, ← word dx, ← word dt, (← words.mapM word).toArray)
  unless (cases.map (·.1)) = ["sine", "square", "rough"] do throw (IO.userError "wrong gate matrix")
  for (name, dx, dt, initial) in cases do
    replay name dx dt initial .forwardEuler "fe"
    unless name = "rough" do replay name dx dt initial .ssprk3 "ssprk3"
    if name = "square" then
      replay "cfl-cap" dx (Float.ofBits (dt.toBits + 1)) initial .forwardEuler "fe"
