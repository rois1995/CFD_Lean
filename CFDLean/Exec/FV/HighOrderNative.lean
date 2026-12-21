import CFDLean.Exec.FV.HighOrderSamples

/-! Native validation and updates for the opt-in periodic invariant-domain reconstruction. -/

namespace CFDLean.Exec.FV.HighOrderNative

/-- A periodic line points left through its incoming face and right through its outgoing face. -/
structure Line where
  incoming : Nat
  outgoing : Nat
  node : Nat
  deriving Inhabited

structure Face (A : Type) where
  owner : Nat
  neighbor : Nat
  direction : Nat
  area : A
  deriving Inhabited

structure Layout (A : Type) where
  volume : Nat → Float
  faces : Array (Face A)
  lines : Nat → Array Line
  multipliers : Array Float
  lobatto : Bool

structure Samples (S : Type) where
  left : S
  middle : Option S
  right : S
  deriving Inhabited

structure Policy (S : Type) where
  finite : S → Bool
  valid : S → Bool
  scale : Option (S → Array (Samples S) → (Bool × Array (Samples S))) := none

def interval (lo hi : Float) (scale : Bool) : Policy Float where
  finite := Float.isFinite
  valid x := x.isFinite && lo ≤ x && x ≤ hi
  scale := if scale then some fun mean lines =>
    let (low, high) := lines.foldl (fun (lo, hi) line =>
      let points := #[line.left, line.middle.getD mean, line.right]
      (points.foldl min lo, points.foldl max hi)) (mean, mean)
    let factor := HighOrderSamples.scaleFactor lo hi mean low high
    let applyFactor := HighOrderSamples.scaleSample mean factor
    (factor < 1, lines.map fun line => ⟨applyFactor line.left, line.middle.map applyFactor, applyFactor line.right⟩)
    else none

/-- An evaluated stage can be reused with its chosen timestep. The rate is already per unit volume. -/
structure Prepared (S : Type) where
  rate : Float
  cell : Nat
  sample : String
  scaledCells : Nat
  limitedCells : Nat
  forward : Float → Array S

def checkedSamples {S : Type} [Inhabited S] (accept : S → Bool) (cell : Nat) (lines : Array (Samples S))
    (message : String) : Except String Unit := do
  for i in [:lines.size] do
    let line := lines[i]!
    for (name, value) in #[("left trace", line.left), ("right trace", line.right)] do
      unless accept value do throw s!"cell {cell} line {i} {name}: {message}"
    if let some middle := line.middle then
      unless accept middle do throw s!"cell {cell} line {i} interior node: {message}"

private def checkedRate (rate : Float) (cell line : Nat) (sample : String) : Except String Float := do
  unless rate.isFinite && 0 ≤ rate do
    throw s!"cell {cell} line {line} {sample}: invalid sample CFL rate"
  return rate

/-- Complete one line of selected samples with the conservative Lobatto middle when used. -/
def lineSamples {S : Type} (coordinates : Components Float S) (lobatto : Bool)
    (left right : S) (lineMean : Unit → S) : Samples S :=
  let middle := if lobatto then
    let center := lineMean ()
    some (coordinates.materialize (coordinates.pack fun k =>
      HighOrderSamples.lobattoMiddle (coordinates.unpack center k)
        (coordinates.unpack left k) (coordinates.unpack right k))) else none
  ⟨left, middle, right⟩

/-- Construct the samples of the executed raw reconstruction in layout order. -/
def cellSamples {A S : Type} [Inhabited S] (layout : Layout A)
    (coordinates : Components Float S) (raw : Array (Array (S × S)))
    (lineMean : Nat → Nat → Line → S) (cell : Nat) : Array (Samples S) :=
  (layout.lines cell).mapIdx fun direction line =>
    let left := ((raw[line.incoming]!)[line.node]!).2
    let right := ((raw[line.outgoing]!)[line.node]!).1
    lineSamples coordinates layout.lobatto left right (fun () => lineMean cell direction line)

/-- The selected samples and the uncorrected group from the same preparation. -/
structure CellSampleRecord (S : Type) where
  mean : S
  raw : Array (Samples S)
  selected : Array (Samples S)

/-- Form the pairs used by both the CFL check and the original ordered scatter. -/
private def prepareInternal {A S : Type} [Inhabited A] [Inhabited S] (layout : Layout A)
    (coordinates : Components Float S) (policy : Policy S)
    (rate : A → S → S → Float) (integrate : A → (Nat → S × S) → S)
    (u : Array S) (raw : Array (Array (S × S))) (unlimited : Option (Array (Array (S × S))))
    (lineMean : Nat → Nat → Line → S)
    (advance : Float → Array S → Array S) (captureSamples : Bool) :
    Except String (Prepared S × Array (CellSampleRecord S)) := do
  let mut selected := #[]
  let mut samples := #[]
  let mut scaledCells := 0
  let mut limitedCells := 0
  for cell in [:u.size] do
    let mean := u[cell]!
    unless policy.valid mean do throw s!"cell {cell} mean: inadmissible state"
    let localLines := cellSamples layout coordinates raw lineMean cell
    if let some unrestricted := unlimited then
      let differs (limited unlim : S) :=
        (List.finRange coordinates.count).any fun k =>
          coordinates.unpack limited k != coordinates.unpack unlim k
      let affected := (layout.lines cell).any fun line =>
        let l := (raw[line.incoming]!)[line.node]!
        let r := (raw[line.outgoing]!)[line.node]!
        let ul := (unrestricted[line.incoming]!)[line.node]!
        let ur := (unrestricted[line.outgoing]!)[line.node]!
        differs l.2 ul.2 || differs r.1 ur.1
      if affected then limitedCells := limitedCells + 1
    let (active, candidates) ← match policy.scale with
      | none => pure (false, localLines)
      | some scale => do
        checkedSamples policy.finite cell localLines "nonfinite reconstruction sample"
        pure (scale mean localLines)
    if active then scaledCells := scaledCells + 1
    checkedSamples policy.valid cell candidates "inadmissible reconstruction sample"
    selected := selected.push candidates
    if captureSamples then samples := samples.push ⟨mean, localLines, candidates⟩

  let qCount := layout.multipliers.size
  let pair (face : Face A) (q : Nat) :=
    let j := face.direction * qCount + q
    ((selected[face.owner]!)[j]!.right, (selected[face.neighbor]!)[j]!.left)
  let mut best : Float × Nat × String := (0, 0, "left trace")
  let directions := (layout.lines 0).size / qCount
  for cell in [:u.size] do
    let lines := layout.lines cell
    let volume := layout.volume cell
    unless volume.isFinite && volume > 0 do throw s!"cell {cell}: invalid volume"
    for j in [:lines.size] do
      let line := lines[j]!
      let localSamples := (selected[cell]!)[j]!
      let incoming := layout.faces[line.incoming]!
      let outgoing := layout.faces[line.outgoing]!
      let (leftNeighbor, left) := pair incoming line.node
      let (right, rightNeighbor) := pair outgoing line.node
      let externalLeft ← checkedRate (rate incoming.area leftNeighbor left) cell j "left trace"
      let externalRight ← checkedRate (rate outgoing.area right rightNeighbor) cell j "right trace"
      let middle := localSamples.middle
      let innerLeft ← checkedRate (rate outgoing.area left (middle.getD right)) cell j "left auxiliary"
      let innerRight ← match middle with
        | some value => checkedRate (rate outgoing.area value right) cell j "right auxiliary"
        | none => pure innerLeft
      let multiplier := layout.multipliers[line.node]!
      let lineWeight := multiplier / directions.toFloat
      let boundaryWeight := lineWeight / (if layout.lobatto then 6 else 2)
      let sideRate (external internal : Float) := multiplier * (external + internal) / (boundaryWeight * volume)
      let mut checks := #[("left trace", sideRate externalLeft innerLeft),
        ("right trace", sideRate externalRight innerRight)]
      if middle.isSome then
        let interiorWeight := lineWeight * (2 / 3)
        checks := checks.push ("interior node", multiplier * (innerLeft + innerRight) /
          (interiorWeight * volume))
      for (sample, rate) in checks do
        let rate ← checkedRate rate cell j sample
        if best.1 < rate then best := (rate, cell, s!"line {j} {sample}")

  let prepared : Prepared S := ⟨best.1, best.2.1, best.2.2, scaledCells, limitedCells, fun dt =>
    let transfers := layout.faces.map fun face => integrate face.area (pair face)
    advance dt transfers⟩
  return (prepared, samples)

/-- Preserve the existing native stage entry point and omit sample capture. -/
def prepare {A S : Type} [Inhabited A] [Inhabited S] (layout : Layout A)
    (coordinates : Components Float S) (policy : Policy S)
    (rate : A → S → S → Float) (integrate : A → (Nat → S × S) → S)
    (u : Array S) (raw : Array (Array (S × S))) (unlimited : Option (Array (Array (S × S))))
    (lineMean : Nat → Nat → Line → S)
    (advance : Float → Array S → Array S) : Except String (Prepared S) :=
  Prod.fst <$> prepareInternal layout coordinates policy rate integrate u raw unlimited lineMean advance false

/-- Capture the exact native samples consumed by the ordinary stage preparation. -/
def prepareWithSamples {A S : Type} [Inhabited A] [Inhabited S] (layout : Layout A)
    (coordinates : Components Float S) (policy : Policy S)
    (rate : A → S → S → Float) (integrate : A → (Nat → S × S) → S)
    (u : Array S) (raw : Array (Array (S × S))) (unlimited : Option (Array (Array (S × S))))
    (lineMean : Nat → Nat → Line → S)
    (advance : Float → Array S → Array S) : Except String (Prepared S × Array (CellSampleRecord S)) :=
  prepareInternal layout coordinates policy rate integrate u raw unlimited lineMean advance true

end CFDLean.Exec.FV.HighOrderNative
