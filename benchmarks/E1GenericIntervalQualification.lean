import CFDLean.Exec.E1.IntervalQualification
import CFDLean.Exec.E1.ExactStep
import Lean.Data.Json

open CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.E1.Interval
open CFDLean.Exec.E1.Interval.Qualification Lean
open scoped CFDLean.Exec.E1 CFDLean.Exec.E1.Interval

private abbrev topology : Mesh ℚ where
  Cell := Fin 3
  Face := Fin 5
  Edge := Empty
  Node := Empty
  Incidence := Fin 8
  Point := Unit
  Area := ℚ
  BoundaryTag := Bool
  cells := #[0, 1, 2]
  orderedFaces := #[0, 1, 2, 3, 4]
  nodePosition := Empty.elim
  cellNodes := fun _ => #[]
  faceEdges := fun _ => #[]
  measure := fun c => #v[(1 : ℚ), 3, 4][c]
  area := fun f => #v[(-1 : ℚ), 1, 1, 1, 1][f]
  incidentCell := fun j => #v[(0 : Fin 3), 1, 1, 0, 1, 1, 2, 2][j]
  incidences := fun c => (#v[(#[0, 3] : Array (Fin 8)), #[1, 2, 4, 5], #[6, 7]][c])
  owner := fun f => #v[(0 : Fin 8), 1, 3, 5, 7][f]
  neighbor := fun f => #v[(.inr false : Sum (Fin 8) Bool), .inl 2, .inl 4, .inl 6, .inr true][f]

private def cells : CellIndex topology where
  slot c := c
  cell_at_slot c := by fin_cases c <;> rfl
  slot_of_cell i := by fin_cases i <;> rfl

private def incidences : IncidenceIndex topology where
  slot i := ⟨#v[(0 : Nat), 0, 1, 1, 2, 3, 0, 1][i], by fin_cases i <;> decide⟩
  incidence_at_slot i := by fin_cases i <;> rfl

private def qView : View ℚ topology :=
  ⟨topology.measure, topology.area, fun right => if right then -2 else 3, 1⟩

private def constant (q : ℚ) : Eval 32 := ⟨round 32 q q⟩

private def iView : View (Eval 32) topology :=
  ⟨fun i => constant (qView.measure i), fun f => constant (qView.area f),
    fun b => constant (qView.exterior b), constant 1⟩

private def load (values : Array ℚ) : Except Failure (topology.Cell → ℚ) :=
  if size : values.size = 3 then .ok (fun c => values[c.val]'(by rw [size]; exact c.isLt))
  else .error .shape

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def success {ε α : Type} [Repr ε] (r : Except ε α) : IO α :=
  match r with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"unexpected failure: {repr error}")

private def reject {α : Type} (r : Except Failure α) (reason : Failure) : IO Unit :=
  match r with
  | .ok _ => throw (IO.userError s!"expected failure: {repr reason}")
  | .error error => require (error == reason) s!"expected {repr reason}, got {repr error}"

private def primitiveControls : IO Unit := do
  for (lo, hi, want) in [(0, 1, none), (-1, 1, none), (-1, 0, some false),
                          (0, 0, some false), (1, 2, some true)] do
    let x : Eval 32 := ⟨round 32 lo hi⟩
    match want with
    | none => reject (auditSign x) .undecidedSign
    | some expected =>
      let _ ← success (auditSign x)
      require (ScalarSign.isPos x == expected) "audited sign differs"
  let zeroBox : Eval 32 := ⟨round 32 (-1) 1⟩
  reject ((constant 1 / zeroBox).result) .undefinedDivision
  reject (evalSqrt zeroBox).result .invalidParameters
  let root ← success (evalSqrt (constant 2)).result
  require (decide (0 ≤ root.lo ∧ root.lo^2 ≤ 2 ∧ 2 ≤ root.hi^2 ∧ root.hi - root.lo = 1/2^32))
    "wrong square-root endpoints"
  reject (load #[1, -1]) .shape

private abbrev FixtureField (α : Type) := topology.Cell → α

private def report (intervals : Array (Eval 32)) (values : Array ℚ) : IO Json := do
  let bounds ← intervals.mapM fun v => success v.result
  require (bounds.size == values.size) "oracle layout differs"
  let mut output := #[]
  for (box, value) in bounds.zip values do
    require (decide (box.lo ≤ value ∧ value ≤ box.hi)) "exact value outside the interval"
    output := output.push #[toString box.lo, toString box.hi, toString value]
  return toJson output

private def layers (dx : FixtureField (Eval 32)) (exact : FixtureField ℚ) : IO Json := do
  let dt : ℚ := 1/8
  let io := operator iView cells incidences
  let qo := operator qView cells incidences
  let ir := io.residual () dx
  let qr := qo.residual () exact
  let tr ← report (Array.ofFn fun i : Fin 8 => traces iView cells incidences dx i)
    (Array.ofFn fun i : Fin 8 => traces qView cells incidences exact i)
  let flux ← report (Array.ofFn fun i : Fin 5 => faceTransfers iView cells incidences dx i)
    (Array.ofFn fun i : Fin 5 => faceTransfers qView cells incidences exact i)
  let residual ← report (fieldValues topology ir) (fieldValues topology qr)
  let mass ← report (fieldValues topology (io.solveMass () ir)) (fieldValues topology (qo.solveMass () qr))
  let fe ← success (checkedEuler iView cells incidences (constant dt) dx)
  let output ← report (fieldValues topology fe) (fieldValues topology (euler qView cells incidences dt exact))
  return Json.mkObj [("traces", tr), ("transfers", flux), ("scatter", residual), ("mass", mass), ("fe", output)]

private def stages (it : ShuOsherTableau (Eval 32)) (qt : ShuOsherTableau ℚ)
    (u : FixtureField (Eval 32)) (v : FixtureField ℚ) : IO Json := do
  let dt : ℚ := 1/8
  let i ← success (runTableau.evaluate (M := Except Failure) (T := Unit) it (fun _ _ _ => ())
    (fun _ _ _ => checkedEuler iView cells incidences (constant dt))
    (fun _ a left b right => checkedField topology (blend a left b right)) () () u it.count (by rfl))
  let q := Id.run (runTableau.evaluate (M := Id) (T := Unit) qt (fun _ _ _ => ())
    (fun _ _ _ => euler qView cells incidences dt) (fun _ => Qualification.blend) () () v qt.count (by rfl))
  let result ← (i.toArray.zip q.toArray).mapM fun (a, b) =>
    report (fieldValues topology a) (fieldValues topology b)
  return toJson result

private def failureControls (u : FixtureField (Eval 32)) : IO Unit := do
  let bad := { iView with measure := fun c => if c == 1 then ⟨round 32 0 1⟩ else iView.measure c }
  let dt := constant (1/8)
  reject (checkedEuler bad cells incidences dt u) .undefinedDivision
  let tab := ssprk3Tableau (constant 1)
  let step : FEAction (ExceptT (Nat × Failure) (StateM (Array Nat))) (Fin tab.count) Unit
      (FixtureField (Eval 32)) := fun label _ _ old => do
    modify (·.push label.val)
    let view := if label.val == 1 then bad else iView
    match checkedEuler view cells incidences dt old with
    | .error reason => throw (label.val, reason)
    | .ok state => pure state
  let combine : BlendAction (ExceptT (Nat × Failure) (StateM (Array Nat))) (Fin tab.count)
      (Eval 32) (FixtureField (Eval 32)) := fun label _ left _ _ => do
    modify (·.push label.val)
    pure left
  let (result, labels) := ((runTableau tab (fun _ _ _ => ()) step combine () () u).run).run #[]
  match result with
  | .error (1, .undefinedDivision) =>
    require (labels == #[0, 1]) "later tableau action ran after mass failure"
  | _ => throw (IO.userError "wrong failure or stage for the mass-action control")

def main : IO Unit := do
  primitiveControls
  let exact ← success (load #[1, -1, 2])
  let interval := fun c => constant (exact c)
  failureControls interval
  let initial ← layers interval exact
  let fe ← stages feTableau feTableau interval exact
  let ssp ← stages (ssprk3Tableau (constant 1)) (ssprk3Tableau 1) interval exact
  IO.println (Json.mkObj [("layers", initial), ("fe", fe), ("ssprk3", ssp),
    ("negative_controls", .bool true)]).compress
