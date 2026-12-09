import CaseFile.Mesh

/-!
# Sampling of initial conditions and exact solutions

Trusted driver code outside the proofs. This module turns the expressions of a condition into one binary64 state per
cell. Cell `i` has center `c` and width `h` from the resolved mesh.

* `center`: the point value `f(c)`.
* `gauss` with `n` points: `(Σ_k w_k f(c + (h / 2) * ξ_k)) / 2`, with Gauss-Legendre nodes `ξ_k` and weights `w_k` on
  `[-1, 1]` in increasing node order.
* `composite` with `m` subcells and `n` points: subcell width `s = h / m`, subcell centers
  `c_j = (c - h / 2) + (j + 0.5) * s`, and `(Σ_j Σ_k w_k f(c_j + (s / 2) * ξ_k)) / (2 * m)`.

Sums are accumulated from zero in the order written. Euler conditions give primitive variables `(ρ, u, p)` at every
point; each point is converted to `(ρ, ρ * u, p / (γ - 1) + 0.5 * ρ * u * u)` before averaging, and the averaged
pressure is `(γ - 1) * (E - 0.5 * m * m / ρ)`. Non-finite values, non-positive densities and non-positive pressures are
rejected with the cell and point.
-/
namespace CaseFile

/-- A Gauss-Legendre node and weight on `[-1, 1]`, as exact decimals `(mantissa, exponent)`. -/
private structure GaussPoint where
  node : Int × Int
  weight : Int × Int

/-- Gauss-Legendre rules with 1 to 8 points, 17 significant digits, in increasing node order. The values were computed
by Newton iteration on the Legendre polynomials in 60-digit decimal arithmetic, with weights
`2 / ((1 - ξ^2) P_n'(ξ)^2)`; `scripts/test_case_file.py` recomputes them. They agree with Abramowitz and Stegun,
Table 25.4. -/
private def gaussTable : Array (Array GaussPoint) := #[
  #[⟨(0, 0), (2, 0)⟩],
  #[⟨(-57735026918962576, -17), (10000000000000000, -16)⟩, ⟨(57735026918962576, -17), (10000000000000000, -16)⟩],
  #[⟨(-77459666924148338, -17), (55555555555555556, -17)⟩, ⟨(0, 0), (88888888888888889, -17)⟩, ⟨(77459666924148338, -17), (55555555555555556, -17)⟩],
  #[⟨(-86113631159405258, -17), (34785484513745386, -17)⟩, ⟨(-33998104358485626, -17), (65214515486254614, -17)⟩, ⟨(33998104358485626, -17), (65214515486254614, -17)⟩, ⟨(86113631159405258, -17), (34785484513745386, -17)⟩],
  #[⟨(-90617984593866399, -17), (23692688505618909, -17)⟩, ⟨(-53846931010568309, -17), (47862867049936647, -17)⟩, ⟨(0, 0), (56888888888888889, -17)⟩, ⟨(53846931010568309, -17), (47862867049936647, -17)⟩, ⟨(90617984593866399, -17), (23692688505618909, -17)⟩],
  #[⟨(-93246951420315203, -17), (17132449237917035, -17)⟩, ⟨(-66120938646626451, -17), (36076157304813861, -17)⟩, ⟨(-23861918608319691, -17), (46791393457269105, -17)⟩, ⟨(23861918608319691, -17), (46791393457269105, -17)⟩, ⟨(66120938646626451, -17), (36076157304813861, -17)⟩, ⟨(93246951420315203, -17), (17132449237917035, -17)⟩],
  #[⟨(-94910791234275852, -17), (12948496616886969, -17)⟩, ⟨(-74153118559939444, -17), (27970539148927667, -17)⟩, ⟨(-40584515137739717, -17), (38183005050511894, -17)⟩, ⟨(0, 0), (41795918367346939, -17)⟩, ⟨(40584515137739717, -17), (38183005050511894, -17)⟩, ⟨(74153118559939444, -17), (27970539148927667, -17)⟩, ⟨(94910791234275852, -17), (12948496616886969, -17)⟩],
  #[⟨(-96028985649753623, -17), (10122853629037626, -17)⟩, ⟨(-79666647741362674, -17), (22238103445337447, -17)⟩, ⟨(-52553240991632899, -17), (31370664587788729, -17)⟩, ⟨(-18343464249564980, -17), (36268378337836198, -17)⟩, ⟨(18343464249564980, -17), (36268378337836198, -17)⟩, ⟨(52553240991632899, -17), (31370664587788729, -17)⟩, ⟨(79666647741362674, -17), (22238103445337447, -17)⟩, ⟨(96028985649753623, -17), (10122853629037626, -17)⟩]]

private def dec (p : Int × Int) : Float :=
  let x := ofDecimal p.1.natAbs p.2
  if p.1 < 0 then -x else x

/-- Nodes and weights of the `n`-point Gauss-Legendre rule on `[-1, 1]`, for `1 ≤ n ≤ 8`. -/
def gaussRule (n : Nat) : Array (Float × Float) :=
  (gaussTable[n - 1]?.getD #[]).map fun g => (dec g.node, dec g.weight)

/-- A quadrature point inside a cell, with its weight and a description for error messages. -/
structure Point where
  x : Float
  weight : Float
  label : String

/-- The points of a sampling rule in a cell with center `c` and width `h`, in summation order. -/
def cellPoints (s : Sampling) (c h : Float) : Array Point :=
  match s with
  | .center => #[⟨c, 1, "the cell center"⟩]
  | .gauss n => (gaussRule n).mapIdx fun k (xi, w) => ⟨c + h / 2 * xi, w, s!"Gauss point {k}"⟩
  | .composite m n => Id.run do
    let sub := h / m.toFloat
    let left := c - h / 2
    let mut out := #[]
    for j in [0:m] do
      let cj := left + (j.toFloat + 0.5) * sub
      for (k, (xi, w)) in (gaussRule n).zipIdx.map (fun (p, k) => (k, p)) do
        out := out.push ⟨cj + sub / 2 * xi, w, s!"subcell {j}, Gauss point {k}"⟩
    return out

/-- Weighted mean of point values with the rule's normalization. -/
def average (s : Sampling) (points : Array Point) (values : Array Float) : Float :=
  match s with
  | .center => values[0]!
  | .gauss _ => (Array.zipWith (fun p v => p.weight * v) points values).foldl (· + ·) 0 / 2
  | .composite m _ => (Array.zipWith (fun p v => p.weight * v) points values).foldl (· + ·) 0 / (2 * m.toFloat)

/-- Whether the sampled values are point samples or quadrature averages, and the rule. -/
def describe : Sampling → String × String
  | .center => ("point-samples", "cell center")
  | .gauss n => ("quadrature-averages", s!"{n}-point Gauss-Legendre per cell")
  | .composite m n => ("quadrature-averages", s!"{m} equal subcells per cell, {n}-point Gauss-Legendre per subcell")

/-- Conservative component names of a model. -/
def components : Model → List String
  | .burgers | .advection _ => ["u"]
  | .euler _ => ["density", "momentum", "energy"]

private def at_ (i : Nat) (p : Point) : String := s!"cell {i}, {p.label} (x = {p.x})"

/-- Sample a condition on a mesh at time `t`. Returns one conservative state per cell. `path` is the JSON path of the
condition. -/
def sample (path : String) (model : Model) (consts : Array Float) (mesh : Mesh) (cond : Condition) (t : Float) :
    Except String (Array (Array Float)) := do
  let mut out := #[]
  for h : i in [0:mesh.widths.size] do
    let pts := cellPoints cond.sampling mesh.centers[i]! mesh.widths[i]
    let value (f : Field) (name : String) (p : Point) : Except String Float := do
      let v := Expr.eval { x := p.x, t, consts } f.expr
      if v.isFinite then pure v else throw s!"{path}.{name}: non-finite value at {at_ i p}"
    match model, cond.fields with
    | .burgers, .burgers u | .advection _, .burgers u =>
      let vs ← pts.mapM (value u "u")
      let a := average cond.sampling pts vs
      if !a.isFinite then throw s!"{path}.u: non-finite average in cell {i}"
      out := out.push #[a]
    | .euler gamma, .euler rho vel pre =>
      let mut qs : Array (Float × Float × Float) := #[]
      for p in pts do
        let r ← value rho "density" p
        let v ← value vel "velocity" p
        let pr ← value pre "pressure" p
        if !(r > 0) then throw s!"{path}.density: density must be positive at {at_ i p}"
        if !(pr > 0) then throw s!"{path}.pressure: pressure must be positive at {at_ i p}"
        qs := qs.push (r, r * v, pr / (gamma - 1) + 0.5 * r * v * v)
      let r := average cond.sampling pts (qs.map (·.1))
      let m := average cond.sampling pts (qs.map (·.2.1))
      let e := average cond.sampling pts (qs.map (·.2.2))
      let pr := (gamma - 1) * (e - 0.5 * m * m / r)
      if !(r.isFinite && m.isFinite && e.isFinite && pr.isFinite) then
        throw s!"{path}: non-finite averaged state in cell {i}"
      if !(r > 0) then throw s!"{path}.density: averaged density must be positive in cell {i}"
      if !(pr > 0) then throw s!"{path}.pressure: averaged pressure must be positive in cell {i}"
      out := out.push #[r, m, e]
    | _, _ => throw s!"{path}: fields do not match the model"
  return out

end CaseFile
