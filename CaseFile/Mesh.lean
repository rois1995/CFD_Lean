import CaseFile.Schema

/-!
# Mesh resolution

Trusted driver code outside the proofs. Given a cell count `N` and a grading, this module produces the binary64 widths
and centers of a mesh of the periodic unit interval `[0, 1]`.

* `uniform`: `dx = 1 / N` for every cell and centers `(i + 0.5) * dx`, the same expressions as `runBurgers` in
  `FVMain.lean`.
* `geometric` with ratio `r ≠ 1`: nodes `x_k = S_k / S_N` with `S_0 = 0`, `S_{k+1} = S_k + r^k` (partial sums of the
  geometric series, `r^k` by repeated multiplication), and `x_N = 1`. `r = 1` uses the uniform rule.
* `widths`: the given values, validated like `parseWidths` in `FVMain.lean`, with the sequential centers of the
  `centers` function there.
* `map`: nodes `g(i / N)` for `i = 0..N`, with `x_0 = 0` and `x_N = 1` set exactly.

For the graded kinds, `widths[i] = x_{i+1} - x_i` and centers are `x_i + widths[i] / 2`. Every result has finite,
positive widths with `|Σ widths - 1| ≤ 1e-12` (the sum is `Array.sum`, as in `parseWidths`).
-/
namespace CaseFile

/-- A resolved mesh. `seamRatio = widths[N-1] / widths[0]` is the width jump across the periodic seam. -/
structure Mesh where
  widths : Array Float
  centers : Array Float
  seamRatio : Float

/-- Sequential centers, as `centers` in `FVMain.lean`. -/
def sequentialCenters (widths : Array Float) : Array Float := Id.run do
  let mut left := 0.0
  let mut xs := #[]
  for w in widths do
    xs := xs.push (left + w / 2)
    left := left + w
  return xs

private def check (path : String) (widths : Array Float) : Except String Unit := do
  if !widths.all (fun w => w.isFinite && w > 0) then throw s!"{path}: each width must be finite and positive"
  if Float.abs (widths.sum - 1) > 1e-12 then throw s!"{path}: widths must sum to one on the unit interval"

private def fromNodes (path : String) (nodes : Array Float) : Except String Mesh := do
  let n := nodes.size - 1
  for i in [0:n] do
    if !(nodes[i]! < nodes[i+1]!) then throw s!"{path}: nodes must be strictly increasing (node {i+1})"
  let widths := Array.ofFn fun i : Fin n => nodes[i.val + 1]! - nodes[i.val]!
  check path widths
  let centers := Array.ofFn fun i : Fin n => nodes[i.val]! + widths[i.val]! / 2
  return ⟨widths, centers, widths[n-1]! / widths[0]!⟩

/-- The uniform mesh, bitwise equal to the implicit uniform mesh of `fv1d`. -/
def uniform (n : Nat) : Mesh :=
  let dx := 1 / n.toFloat
  ⟨Array.replicate n dx, Array.ofFn fun i : Fin n => (i.val.toFloat + 0.5) * dx, 1⟩

/-- Resolve a grading for `n ≥ 1` cells. `consts` are the constant values. -/
def resolveMesh (n : Nat) (consts : Array Float) : Grading → Except String Mesh
  | .uniform => pure (uniform n)
  | .geometric r => if r == 1 then pure (uniform n) else do
    let mut sums := #[0.0]
    let mut p := 1.0
    for _ in [0:n] do
      sums := sums.push (sums.back! + p)
      p := p * r
    let total := sums.back!
    if !total.isFinite then throw "$.mesh.grading.ratio: the geometric series overflows"
    let nodes := (sums.map (· / total)).set! n 1
    fromNodes "$.mesh.grading" nodes
  | .widths ws => do
    if ws.size != n then throw s!"$.mesh.grading.values: expected one width per cell ({n}), found {ws.size}"
    check "$.mesh.grading.values" ws
    return ⟨ws, sequentialCenters ws, ws[n-1]! / ws[0]!⟩
  | .map f => do
    let path := "$.mesh.grading.expression"
    let g := Array.ofFn fun i : Fin (n + 1) =>
      Expr.eval { xi := i.val.toFloat / n.toFloat, consts } f.expr
    for h : i in [0:g.size] do
      if !g[i].isFinite then throw s!"{path}: non-finite value at xi = {i}/{n}"
    if Float.abs g[0]! > 1e-12 then throw s!"{path}: g(0) must be 0 within 1e-12"
    if Float.abs (g[n]! - 1) > 1e-12 then throw s!"{path}: g(1) must be 1 within 1e-12"
    fromNodes path ((g.set! 0 0).set! n 1)

end CaseFile
