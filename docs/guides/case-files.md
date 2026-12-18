# Case files

A version 1 case file describes a 1D simulation case in JSON: the model, constants, mesh, initial condition, optional exact
solution, scheme and time settings. The `CaseFile` library decodes and checks it, resolves the mesh and samples the
states. `fv1d --case` runs it. `caseCheck` prints the resolved case for tests and debugging.

```sh
lake build fv1d caseCheck
.lake/build/bin/fv1d --case cases/burgers-sine.json --output runs/sine
.lake/build/bin/fv1d --case cases/euler-density-wave.json --cells 160 --output runs/wave --snapshot-every 10
.lake/build/bin/caseCheck cases/euler-density-wave.json --cells 64 --time 0.125
```

[Version 2](#periodic-2d-schema-version-2) configures periodic advection, Burgers, Euler and
[indexed 2D runs](#indexed-2d-schema-version-2) in `fv2d`.

For optional first-order periodic Euler speed checks, see the
[F7 Rusanov policies and installed replay](f7-euler-face-policies.md).
For bounded Euler runs with wall and open patches, see the
[F8 physical boundary format and replay](f8-euler-boundaries.md).

## Running a case

The CLI requires a JSON case file. [Driver amendment 3](../../specifications/FV1D-driver-amendment-3.md)

```text
fv1d --case FILE [--cells N] [--snapshot-every K] [--dump] [--output DIR] [--e1-budget NUM/DEN] [--e1s-budget NUM/DEN] [--e1i-budget NUM/DEN --e1i-width NUM/DEN]
```

- `--cells N` overrides `mesh.cells`. With `widths` grading it must equal the number of values.
- `--snapshot-every K` overrides `output.snapshot_every` for a saved run. Use `--output DIR` to save a run.
- `--dump` prints the final cell values. The [certificate budgets](run-output.md#e1-evidence-for-the-first-burgers-stage)
  require `--output` and apply to eligible runs.
- The [E1I-M budgets](run-output.md#e1i-m-evidence-for-uniform-burgers-muscl) are a pair.
  They apply to uniform Burgers MUSCL and require `--output`.
- The case is loaded and fully checked before the output directory is created: schema, mesh, sampling of the initial
  condition and of the exact solution at `t = 0`, Euler admissibility at every point and cell mean, finiteness and
  resource limits. Invalid input exits with code 1 and the `CaseFile` message, and writes nothing.
- The run uses the unified interface ([time integrators](time-integrator.md)) and the accepted `burgersStep` and
  `eulerStep` dispatch with the same stage checks. Uniform grading runs on the uniform mesh `dx = 1 / N`, so E1/E1S
  eligibility requires a positive-step, first-order Burgers SSPRK3 run with uniform grading and fixed policy. Every other grading runs on
  explicit widths.
- Euler runs use γ from the case in the flux, the wave speeds, the stage checks and admissibility (pressure
  `(γ − 1) * (E − m * m / (2 * ρ))`). The manifest records it in `parameters.gamma`.
- With an `exact_solution`, the driver samples it at the actual final time with its own sampling, writes
  `reference.csv` and prints `L1 errors = …` (one value per component, `Σ widths[i] * |q_i − ref_i|`).
- The [run format](run-output.md) records the case in the manifest object `case`.

### Stop rules and exit codes

The driver uses `time.cfl` to plan timesteps. It applies `time.cfl_max` at every FE input, including intermediate
SSP stages. Fixed policies plan from the initial wave speed, and the adaptive policy recalculates the timestep
from each step's starting field. [Timestep rules](time-integrator.md#choose-a-timestep-in-fv1d)

Schema version 1 now accepts `time.cfl_max`. Existing files use the default stop threshold of 1, so a run that
previously hit the planning CFL stop may complete. Completed runs with valid CFL settings preserve their timesteps,
states, numerical diagnostics and stdout. Set `time.cfl_max` equal to `time.cfl` to restore the strict stop. A
planning CFL above 1 requires an explicit threshold at least as large as that CFL.

| Exit code | Meaning |
| --- | --- |
| 0 | The run completed and, with `--output`, wrote `run.json`. |
| 1 | Invalid command line or invalid case: schema, expressions, mesh, sampling, admissibility, resource limits, or an exact solution that is not finite at `t = 0` or at the planned final time. Nothing is written. |
| 2 | The run plan failed (zero initial speed with positive `steps`, more than 10^9 steps, invalid initial speed), which also writes nothing, or the run stopped (stage CFL stop, inadmissible state), which keeps the snapshots written so far and no `run.json`. |

| Example | What it shows | Command |
| --- | --- | --- |
| [`burgers-sine.json`](../../cases/burgers-sine.json) | Center-sampled Burgers sine, fixed steps | `fv1d --case cases/burgers-sine.json` |
| [`euler-density-wave.json`](../../cases/euler-density-wave.json) | Euler density wave with a Gauss-sampled exact solution | `fv1d --case cases/euler-density-wave.json` |
| [`burgers-square-wave.json`](../../cases/burgers-square-wave.json) | `if` data, `composite` sampling, `map` grading, MUSCL without a limiter | `fv1d --case cases/burgers-square-wave.json` |
| [`euler-periodic-shock-tube.json`](../../cases/euler-periodic-shock-tube.json) | γ = 1.4, two discontinuities, MUSCL van Leer, SSPRK3, fixed policy; an artificial hot spot keeps the stage checks passing | `fv1d --case cases/euler-periodic-shock-tube.json` (100 cells, about 25 s) |
| [`euler-shock-tube-adaptive.json`](../../cases/euler-shock-tube-adaptive.json) | Plain shock tube, γ = 1.4, MUSCL van Leer, FE with the adaptive policy | `fv1d --case cases/euler-shock-tube-adaptive.json` |

### Burgers flux selection

Burgers cases accept optional `scheme.flux`. Use `"hll"` with
`"reconstruction": "first-order"` or use `"rusanov"` to select the
default Burgers flux explicitly. Advection and Euler cases reject
`scheme.flux` at decode time. HLL supports FE, SSPRK2 and SSPRK3 on
periodic 1D and periodic 2D meshes. Indexed Burgers supports FE, with
prescribed boundary values and either HLL or Rusanov. Its time settings
select either an explicit fixed `dt` or a fixed or adaptive CFL-controlled
schedule.

The HLL scheduler sums the selected area-weighted Davis speeds over
all face occurrences of each cell and divides once by its measure. The
largest normalized cell rate plans the timestep and the guard checks it
again at every FE input. On a uniform periodic line the resulting CFL
can be twice the legacy maximum-face CFL at the same timestep.
CFL-controlled HLL and indexed Burgers cases require
`0 < cfl ≤ cfl_max ≤ 1`. With explicit `dt`, indexed Burgers checks the
unit CFL limit at each step.

These runs report Float certification as unavailable. Their
`exact_real_refinement` field identifies the conditional exact-real
path. See the [periodic line](../../cases/hll-burgers-line.json),
[periodic grid](../../cases/hll-burgers-periodic-grid.json) and
[indexed triangles](../../cases/hll-burgers-indexed-triangles.json) examples.

### Reconstructed invariant domains

Set `scheme.invariant_domain` to opt in on a uniform periodic line or a
zero-shear Cartesian mesh. The update uses Rusanov and supports FE, SSPRK2
and SSPRK3. The configuration depends on the model and reconstruction.

| Model and reconstruction | `invariant_domain` |
| --- | --- |
| Burgers MUSCL | `{"mode":"check","bounds":[-0.5,1.5]}` with minmod, MC, superbee, van Leer, van Albada or Barth–Jespersen |
| Burgers WENO-JS5 | `{"mode":"scale","bounds":[-0.5,1.5]}` with finite ordered bounds that include the initial means |
| Euler MUSCL or WENO-JS5 | `{"mode":"check"}` for strict positive density and pressure on all conserved samples |

The CFL settings must satisfy `0 < cfl ≤ cfl_max ≤ 1`. The driver sums
the external and auxiliary rates incident on each reconstruction sample,
then divides by its weighted subcell volume. It plans with the largest of
those normalized rates and checks it at every actual Forward Euler input.
The diagnostic identifies the step, stage, cell and sample when a
reconstruction or CFL check fails.

Burgers WENO scales the raw face and interior samples about the cell mean
with one factor per cell. The Euler guard requires admissible raw samples
before flux evaluation. The run manifest records the selected mode,
the maximum stage CFL and the number of cell-stage scaling or slope-limiter
activations. The MUSCL count compares each cell's selected traces with the
unlimited form of the same reconstruction.
The conditional exact-real guarantees are listed in
`exact_real_refinement`. Float certification is reported as unavailable
with reason `unsupported-invariant-domain-reconstruction`.

## Convergence study of your own case

```sh
lake build fv1d caseCheck
python3 tools/convergence.py runs/wave-order --case cases/euler-density-wave.json \
  --reference exact --resolutions 16,32,64
python3 tools/convergence.py runs/shock-order --case cases/euler-shock-tube-adaptive.json \
  --reference self --resolutions 16,32,64
python3 tools/convergence.py runs/sine-order --case cases/burgers-sine-characteristics.json \
  --reference burgers-characteristics --resolutions 20,40,80,160
```

Use a case with `time.final_time` and a grading that supports different cell counts. Exact mode uses
the declared `exact_solution` on each mesh. Self mode uses successive fine and coarse solutions and requires
uniform or map grading and doubling resolutions. Self mode needs at least three levels to estimate an order.
The named Burgers reference requires the spelling `0.5 + sin(2*pi*x)` in `initial_condition.u`, allowing whitespace
variations, and `time.final_time < 1/(2*pi)`. It compares against characteristic cell averages and accepts any
initial sampling rule. Center sampling introduces a point-to-cell-average difference of order `h²` for smooth
data, while Gauss sampling approximates the initial cell average by quadrature. The tool defaults to exact mode
when an exact solution is declared and to self mode otherwise. The result is an empirical binary64 measurement.
[Norms, orders and report files](run-output.md#convergence-study-of-your-own-case)

## Trust boundary

The library is trusted driver code outside the proofs. It produces
binary64 inputs: widths, the initial state and the reference state. The E1 and E1S certificates start from the initial
state words and exclude initialization, so case files do not change them. The 1D reader imports only Lean core. The 2D reader uses the accepted periodic mesh generator. There are no proofs about the parser or the evaluator.

## caseCheck

`caseCheck FILE [--cells N] [--time T]`

- `--cells N` overrides `mesh.cells` (1 ≤ N ≤ 10^7).
- `caseCheck --sha256 FILE` prints only the SHA-256 of the file bytes (for tests of the hash).
- `--time T` is the exact-solution time. It is required when the case has an `exact_solution`. `T` is an expression
  without variables, for example `0.125` or `1/8`, with a finite value ≥ 0.

The output is one compact JSON object. Every binary64 value is a decimal string of its unsigned 64-bit word
(`*_word` keys, `widths`, `centers` and the states).

| Key | Content |
| --- | --- |
| `schema_version`, `description`, `model`, `constants` | Resolved configuration. Constants keep their source and add `value_word`. |
| `mesh` | `cells`, `grading`, `domain` and `seam_ratio_word` (`widths[N-1] / widths[0]`). |
| `widths`, `centers` | One word per cell, in cell order. |
| `initial_condition` | `sampling` (kind, parameters, `values` = `point-samples` or `quadrature-averages`, `rule`), `fields`, `components` and `state`. |
| `exact_solution` | The same keys plus `time_word`, or null without an exact solution. |
| `scheme`, `time`, `output` | Decoded settings. The `time` object includes `cfl_word` and `cfl_max_word`. |
| `sha256` | SHA-256 of the raw file bytes. |

`state` has one array per cell with the conservative components (`u` for Burgers; `density`, `momentum`, `energy` for
Euler). The exit code is 0 on success and 1 for invalid input. The message on standard error names the JSON path of the
offending field, for example `caseCheck: $.mesh.grading.ratio: must be greater than zero`.

## Expressions

Expressions are JSON strings. They have two static types, number and boolean. Every syntax, name and type error is
reported when the file is loaded, with the character offset (0-based, in code points) and the expected token.

```ebnf
expr   = "if" expr "then" expr "else" expr | or ;
or     = and { "or" and } ;
and    = not { "and" not } ;
not    = "not" not | cmp ;
cmp    = sum [ ( "<" | "<=" | ">" | ">=" | "==" | "!=" ) sum ] ;
sum    = term { ( "+" | "-" ) term } ;
term   = unary { ( "*" | "/" ) unary } ;
unary  = ( "-" | "+" ) unary | power ;
power  = atom [ "^" unary ] ;
atom   = number | name | name "(" expr { "," expr } ")" | "(" expr ")" ;
number = digits [ "." digits ] [ exponent ] | "." digits [ exponent ] ;
exponent = ( "e" | "E" ) [ "+" | "-" ] digits ;
name   = ( letter | "_" ) { letter | digit | "_" } ;
```

- `^` is right-associative and binds tighter than unary minus: `-x^2 = -(x^2)`, `2^3^2 = 2^9`, `2^-1 = 0.5`.
- Comparisons are non-associative: `a < b < c` is an error.
- `if` is only allowed where `expr` is: at the top, in parentheses or as a function argument (`1 + (if … else …)`).
- `if` needs a boolean condition and numeric branches. Comparisons take numbers and return booleans. `and`, `or` and
  `not` take booleans. The whole expression must be a number. There are no boolean literals.
- Number literals are converted with correct rounding (round to nearest, ties to even) from their exact decimal value.
  Literals have no sign; `-` is the unary operator. `1.` and `1e` are malformed, and a letter, digit or `.` directly
  after a number is an error (`2pi`).
- Functions: `sin cos tan exp log sqrt abs tanh floor` take one argument; `min max` take two. `log` is the natural
  logarithm. `min(a, b) = if a <= b then a else b` and `max(a, b) = if a <= b then b else a`.
- `pi` is the binary64 value nearest π, `3.141592653589793115997963…` (word `4614256656552045848`).
- `^` is C `pow` (`Float.pow`) for every exponent, so the result is deterministic for a given C library. A negative
  base with a non-integer exponent gives NaN.
- `+ - * /`, comparisons, `abs`, `floor`, `sqrt`, `min` and `max` are IEEE 754 binary64 operations. The other functions
  call the platform C library.
- Division by zero and domain errors give non-finite values. Sampling and mesh resolution reject them with the cell and
  field (see below).
- There are no user functions, loops, recursion or string operations, so evaluation always terminates.

### Names

| Name | Where it is available |
| --- | --- |
| `x` | Physical coordinate in initial-condition and exact-solution fields. |
| `t` | Exact-solution fields only. |
| `xi` | A grading map only. |
| `y` | Physical coordinate in initial-condition and exact-solution fields of 2D cases. |
| Constants | Everywhere after their definition (a constant sees only earlier constants and `pi`). |

Reserved words cannot name a constant: `if then else and or not`, the function names, `pi`, `x`, `y`, `t` and `xi`.

## Schema version 1

The domain is always the periodic unit interval `[0, 1]`. Unknown keys are errors at every level. Expressions are JSON
strings and numeric parameters are JSON numbers. JSON numbers are converted to binary64 with correct rounding from
their exact decimal value. Integers must have an exact integer value (`200`, `2e2`). Lean's JSON parser keeps the last
value of a duplicated key.

| Key | Required | Rule |
| --- | --- | --- |
| `schema_version` | yes | `1` |
| `description` | no | string |
| `model` | yes | `{"name": "burgers"}`, `{"name": "euler", "gamma": G}` with finite `G > 1`, or `{"name": "advection", "velocity": A}` with finite signed scalar `A` |
| `constants` | no | array of `{"name": N, "value": E}`, evaluated in order; names are identifiers, not reserved, not duplicated; values must be finite |
| `mesh.cells` | yes | integer from 1 to 10^7 |
| `mesh.grading` | yes | see [grading](#grading) |
| `initial_condition` | yes | `sampling` and the model fields |
| `exact_solution` | no | `sampling` and the model fields; expressions may use `t` |
| `scheme.reconstruction` | yes | `first-order`, `muscl` or `weno-js5` |
| `scheme.flux` | no, Burgers only | `rusanov` (default) or `hll` with `first-order`. |
| `scheme.invariant_domain` | no | [Reconstructed invariant-domain mode](#reconstructed-invariant-domains). |
| `scheme.limiter` | with `muscl` only, optional, default `none` (unlimited) | `none`, `minmod`, `mc`, `superbee`, `vanleer`, `vanalbada`. Uniform Burgers and Euler also accept `barth-jespersen`. |
| `scheme.weno_epsilon` | with `weno-js5` only | finite, > 0, default `1e-6` |
| `time.integrator` | yes | `fe`, `ssprk2` or `ssprk3` |
| `time.cfl` | yes | Finite positive planning CFL |
| `time.cfl_max` | no | Finite positive stage stop threshold, at least `time.cfl`. Defaults to 1. |
| `time.policy` | no | `fixed` (default) or `adaptive` |
| `time.final_time`, `time.steps` | exactly one | `final_time` finite > 0; `steps` integer ≥ 0 and only with `fixed` |
| `output.snapshot_every` | no | integer ≥ 1 |

Resource limits stop a typo from exhausting memory: at most 10^7 cells, at most 10^8 `subcells`, and for each
condition at most 10^8 quadrature points in total (cells × points per cell, where `center` has 1 point, `gauss` n and
`composite` m × n).

The model fields are `u` for Burgers and advection, and `density`, `velocity`, `pressure` (primitive variables) for
Euler. A field of another model is an error. `sampling` is required for both conditions and has no default.

Advection uses the upwind flux, and its planning and checked-stage speed is `|A|`. With zero velocity and a
positive final time, the run takes one step and its exact reference preserves the initial state. A positive fixed
step count requires a nonzero initial speed. The [periodic sine case](../../cases/advection-sine.json) includes a translated exact solution.

A missing limiter selects unlimited MUSCL. The limiter names map to the Lean constructors `.none`, `.minmod`,
`.mc`, `.superbee`, `.vanLeer` and `.vanAlbada`. A uniform cell has symmetric face offsets. Bounding both
centred traces by the three neighbouring means yields the MC slope in one dimension. The
`barth-jespersen` setting uses that same implementation and records the selected name in the run.
Requests for the existing certificates use the canonical `mc` setting and its established scope.

### Burgers example

[`cases/burgers-sine.json`](../../cases/burgers-sine.json):

```json
{
  "schema_version": 1,
  "description": "Center-sampled Burgers sine, 200 fixed steps.",
  "model": { "name": "burgers" },
  "mesh": { "cells": 200, "grading": { "kind": "uniform" } },
  "initial_condition": { "sampling": { "kind": "center" }, "u": "0.5 + sin(2*pi*x)" },
  "scheme": { "reconstruction": "first-order" },
  "time": { "integrator": "ssprk3", "cfl": 0.4, "policy": "fixed", "steps": 200 }
}
```

The former built-in initialized the same sine with a different order of binary64 operations. At N = 200
the measured maximum difference is 224 ulp (8.33e-16 absolute) across 48 cells. The Euler case uses Gauss
quadrature in place of the former analytic mean evaluation. [Sampling and timestep bounds](../../specifications/FV1D-driver-amendment-3.md#binary64-behavior)

A periodic exact solution can use `floor`, for example the linear advection profile
`sin(2*pi*(x - 2*t - floor(x - 2*t)))`.

### Euler example

[`cases/euler-density-wave.json`](../../cases/euler-density-wave.json):

```json
{
  "schema_version": 1,
  "description": "Periodic Euler density wave, gamma 2, velocity 2.",
  "model": { "name": "euler", "gamma": 2 },
  "mesh": { "cells": 80, "grading": { "kind": "uniform" } },
  "initial_condition": {
    "sampling": { "kind": "gauss", "points": 5 },
    "density": "1 + (pi/8)*sin(2*pi*x)", "velocity": "2", "pressure": "1"
  },
  "exact_solution": {
    "sampling": { "kind": "gauss", "points": 5 },
    "density": "1 + (pi/8)*sin(2*pi*(x - 2*t))", "velocity": "2", "pressure": "1"
  },
  "scheme": { "reconstruction": "first-order" },
  "time": { "integrator": "fe", "cfl": 0.4, "policy": "adaptive", "final_time": 0.125 }
}
```

## Grading

`N` is `mesh.cells` or the `--cells` override. Every grading produces finite, positive widths with
`|Σ widths − 1| ≤ 1e-12`. The sum uses `Array.sum`. The seam ratio
`widths[N−1] / widths[0]` is reported in the resolved metadata.

| Kind | Parameters | Rule |
| --- | --- | --- |
| `uniform` | none | `dx = 1 / N` for every cell and centers `(i + 0.5) * dx`. |
| `geometric` | `ratio` r, finite > 0 | `S_0 = 0`, `S_{k+1} = S_k + r^k` (with `r^k` by repeated multiplication), nodes `x_k = S_k / S_N`, `x_N = 1`. So `widths[i] ∝ r^i`. `r = 1` uses the uniform rule. A series that overflows is an error. |
| `widths` | `values`, array of N numbers | The given finite positive widths and sequential centers (`left + w / 2`, then `left := left + w`). |
| `map` | `expression` g in `xi` | Nodes `g(i / N)` for `i = 0..N`, with `i / N` computed as `i.toFloat / N.toFloat`. Every value must be finite, `|g(0)| ≤ 1e-12` and `|g(1) − 1| ≤ 1e-12`. Then `x_0 = 0` and `x_N = 1` exactly, and the nodes must be strictly increasing. |

For `geometric` and `map`, `widths[i] = x_{i+1} − x_i` and centers are `x_i + widths[i] / 2`.

The domain is periodic, so cell `N−1` is next to cell 0. A geometric grading has a seam ratio of about `r^(N−1)`: a
mild ratio over many cells gives a large width jump at the seam (for `r = 1.01` and `N = 200`, about 7.2). Check
`seam_ratio_word` before using such a mesh, or use a `map` whose derivative is periodic.

## Sampling

Cell `i` has center `c` and width `h` from the resolved mesh. Sums are accumulated from zero in the order written,
with the Gauss-Legendre nodes `ξ_k` in increasing order.

| Kind | Parameters | Value |
| --- | --- | --- |
| `center` | none | Point sample `f(c)`. |
| `gauss` | `points` n, 1..8 | `(Σ_k w_k f(c + (h / 2) * ξ_k)) / 2` |
| `composite` | `subcells` m ≥ 1, `points` n, 1..8 | `s = h / m`, `c_j = (c − h / 2) + (j + 0.5) * s`, value `(Σ_j Σ_k w_k f(c_j + (s / 2) * ξ_k)) / (2 * m)` |

`gauss` with one point equals `center`. Use `composite` for discontinuous data. The `values` metadata is
`point-samples` for `center` and `quadrature-averages` otherwise, and `rule` names the rule.

The nodes and weights for n = 1..8 are hard-coded in `CaseFile/Sample.lean` as 17-significant-digit decimals. They
were computed by Newton iteration on the Legendre polynomials in 60-digit decimal arithmetic, and the test recomputes
them. Each binary64 value is the correctly rounded value of its 17-digit decimal, which can be 1 ulp away from the
correctly rounded true node or weight.

Euler conditions give primitive variables `(ρ, u, p)` at every quadrature point. Every point must have `ρ > 0` and
`p > 0`. Each point is converted to the conservative state `(ρ, ρ * u, p / (γ − 1) + 0.5 * ρ * u * u)`, and the
conservative components are averaged. The averaged state must be finite with `ρ > 0` and
`p = (γ − 1) * (E − 0.5 * m * m / ρ) > 0`.

The exact solution uses the same rules at the requested time `t`. Its expressions see `x` and `t`.

## Periodic 2D schema version 2

```sh
lake build fv2d caseCheck
.lake/build/bin/fv2d --case cases/burgers2d-sine-sheared-bj.json --cells 32 --output runs/burgers2d
.lake/build/bin/fv2d --case cases/advection2d-sine-cosine.json --cells 32 --output runs/cartesian
.lake/build/bin/fv2d --case cases/advection2d-sine-cosine-sheared-bj.json --cells 32 --output runs/sheared
.lake/build/bin/fv2d --case cases/euler2d-density-wave.json --cells 32 --output runs/euler2d
.lake/build/bin/caseCheck cases/advection2d-sine-cosine-sheared-bj.json --cells 4 --time 0.5
```

| Key | Rule |
| --- | --- |
| `schema_version` | `2`. Version 1 retains the 1D schema above. |
| `model` | `{"name":"advection","velocity":[ax,ay]}` with finite components, `{"name":"burgers"}` with flux direction `(1,1)`, or `{"name":"euler","gamma":1.4}` with `gamma > 1`. |
| `mesh` | `{"kind":"periodic-2d","cells":N,"shear":s}`. `N ≥ 2` is the count in each direction and `s` defaults to 0. Euler requires `s = 0`. |
| `initial_condition`, `exact_solution` | The initial condition is required and the exact solution is optional. Each has `sampling`. Scalar models use an expression `u`. Euler uses primitive expressions `density`, `velocity` as `[vx, vy]`, and `pressure`. |
| `scheme.reconstruction` | `first-order` or `muscl` for all three models. Cartesian Burgers and Euler also accept `weno-js5`. |
| `scheme.flux` | Optional on Burgers. `rusanov` (default) or `hll` with `first-order`. |
| `scheme.invariant_domain` | Optional [reconstructed invariant-domain mode](#reconstructed-invariant-domains). |
| `scheme.limiter` | With MUSCL, `none` (default) or `barth-jespersen`. Cartesian Burgers and Euler also accept `minmod`, `mc`, `superbee`, `vanleer` and `vanalbada`. |
| `scheme.weno_epsilon` | Positive regularization for `weno-js5`, default `1e-6`. |
| `time`, `output` | The same time keys, policies, stop rules and snapshot cadence as in version 1. |

Euler checks each sampled primitive state and averages conservative quantities over the cell. The
[density wave example](../../cases/euler2d-density-wave.json) transports a two-dimensional density
field with constant pressure and velocity. All three integrators (`fe`, `ssprk2`, `ssprk3`) use
Rusanov with the selected reconstruction. At each Forward Euler input the driver validates the cell states
and divides the sum of area-weighted incident wave speeds by twice the cell volume. The maximum
cell rate sets the timestep scale. Output includes density, both momenta and total energy density.
Periodic boundary transfer is zero. Runtime admissibility checks and numerical conservation controls
cover this execution path.

The directional limiter uses the generated row-major periodic cells and the east and north face families.
Its backward and forward differences come from adjacent averages along the face normal. The shared limiter
supplies one slope for the pair of faces in that direction.
Barth–Jespersen in two dimensions scales a cell gradient using the bounds at its four faces.
Euler checks the reconstructed conservative states. If any face trace is inadmissible, all traces
from that cell use its average for that stage. The flux and CFL reduction consume the same traces.

WENO uses five periodic cell averages in the direction normal to the face. The transverse CWENO
reconstruction turns five of those face averages into a polynomial along the face. Three Gauss points
then supply the pair states for the integrated Rusanov flux. If any point on a side is inadmissible,
that side uses its cell mean at all three points. The stage CFL takes the largest wave speed among
the points of each face. Euler and Burgers use the same reconstruction and quadrature interface.
Choose `fe`, `ssprk2` or `ssprk3` independently of the reconstruction. A convergence study intended
to measure fifth-order spatial behavior needs a separate time-step refinement check.

The affine map sends the logical point `(ξ, η)` to `(ξ + s*η, η)`. Expressions use physical `x` and `y`,
and exact solutions may use `t`. Write `x - s*y` to recover the logical first coordinate from a case constant
`s`. The benchmark files keep this constant equal to the mesh shear. Periodic 2D cases reject 1D grading.
Sheared cases retain unlimited
MUSCL and Barth–Jespersen where supported. The directional limiters require a Cartesian grid.
The generated geometry and logical wave speed must be finite. The Burgers study cases use
`1 + sin(2*pi*(x - s*y + y))/4` with `s` equal to `mesh.shear`, as checked by the native regression.

- `center` evaluates at the affine image of the logical centre.
- `gauss` with `points: n` takes the tensor product of the 1D Gauss rule at `n × n` mapped points.
- `composite` with `subcells: m` applies that rule in each of `m × m` subcells in logical coordinates.
  The affine Jacobian is one. The rule computes the cell mean with the corresponding tensor weights.

The limits apply to all `N²` cells and the total quadrature points per condition. A case allows up to `10^7`
cells and `10^8` points per condition. The reader validates geometry, samples and the represented timestep plan
before creating output. The length in the CFL formula is the logical spacing `q = 1/N`, and the speed is
`|ax - s*ay| + |ay|` for advection. Burgers computes the speed from the Rusanov dissipation
on each reconstructed face pair at every Forward Euler input. It sums those coefficients over
the four incident records of each cell, divides by twice its volume, takes the maximum, and
multiplies by `q`. Adaptive runs recompute the starting speed each step and clip to the remaining time. For a fixed final time, the driver divides the
target by the number of steps needed to respect the initial cap. Fixed zero-step runs validate and save step zero.
[Driver amendment and continuity bounds](../../specifications/MD-muscl-exec-driver-amendment-1.md)

The CLI takes `fv2d --case FILE` with optional `--cells N`, `--snapshot-every K`, `--dump` and `--output DIR`.
`--cells` overrides the per-direction count. The periodic route rejects certification budgets.
`caseCheck` reports per-direction and total cell counts, shear, centre and vertex words, sampled state words
and hashes. Use `--time` to resolve a declared exact solution.

## Indexed 2D (schema version 2)

```sh
lake exe fv2d --case cases/fixed-euler-triangles.json --dump --output runs/triangles
lake exe caseCheck cases/fixed-euler-triangles.json
```

The one-step fixtures include
[scalar triangles](../../cases/fixed-scalar-triangles.json),
[scalar patch](../../cases/fixed-scalar-patch.json),
[Euler triangles](../../cases/fixed-euler-triangles.json),
[Euler patch](../../cases/fixed-euler-patch.json) and
[Burgers HLL triangles](../../cases/hll-burgers-indexed-triangles.json).
The retired `--model` and `--mesh triangles|patch` options point to these cases.

| Key | Indexed mesh setting |
| --- | --- |
| `mesh.kind` | `"indexed-2d"`. All cell indices are zero-based. |
| `mesh.cells` | Ordered objects with a finite positive `volume` and at least three finite `vertices` as `[x,y]` pairs. Output centers are arithmetic means of the vertices. |
| `mesh.faces` | Ordered `{"owner":0,"neighbour":1,"area":[-1,2]}` records. The vector points outward from the owner. |
| `mesh.boundaries` | Ordered records with `owner`, outward `area` and optional string `name`. |
| `mesh.name` | Optional name written to the run manifest's `mesh.kind`, defaulting to `"indexed-2d"`. The bundled cases save their legacy fixture names. |
| `model` | `{"name":"advection","velocity":[1,2]}`, `{"name":"burgers"}`, or `{"name":"euler","gamma":2}`. Gamma must exceed 1. |
| `initial_condition.values` | One number per cell for advection and Burgers, or one Euler primitive object such as `{"density":2,"velocity":[1,-1],"pressure":5}`. |
| `boundary_condition` | Advection and Burgers require `{"kind":"prescribed","values":[…]}` with one number per boundary face. Euler requires `{"kind":"copy-owner"}` and uses the input state of each face's owner on every step. |
| `scheme.reconstruction` | `"first-order"`. |
| `scheme.flux` | Optional on Burgers. `"rusanov"` (default) or `"hll"`. |
| `time` | `{"integrator":"fe","policy":"fixed","dt":0.125,"steps":1}`. The timestep must be finite and positive, and the step count can be 0 through `10^9`. |
| `output.snapshot_every` | Optional positive step count for structured output. `--snapshot-every` overrides it. |

The reader checks volumes, finite coordinates and area vectors, valid indices and distinct interior owners and
neighbours. Cell closure and agreement between polygon vertices, volumes and areas are the case author's
responsibility. The explicit `dt` benchmark mode uses its supplied timestep directly. `--cells` applies only to periodic cases.

Indexed Euler and Burgers can also use `"time":{"integrator":"fe","policy":"adaptive","cfl":0.15,"final_time":0.2}`.
The driver checks the selected flux rate at every Forward Euler input and clips the final step to the
requested time. The Burgers reduction divides by the cell volume. The Euler reduction divides by twice
the cell volume and the Euler driver also checks density and pressure on the updated state. It accepts the same fixed and adaptive schedule fields as the periodic time
reader. For this CFL-controlled route, `--dump` prints the final cell states in cell order. Structured output
records the timestep and the signed boundary rate at each step, so the change in each weighted conserved
quantity can be compared with the time-integrated boundary transfer. The CLI reports the completed step count
and final time on the `steps` line.

The driver prints initial and final amounts and the boundary rate of the last step. For explicit `dt` cases, `--dump` prints the last
step's interior face transfers in record order, then final cell states in cell order. Zero steps produce a zero
boundary rate and no face lines. `caseCheck` reports the decoded geometry and conserved initial and exterior
state words with hashes. Geometry record hashes cover the compact JSON arrays, including indices and boundary
names. State hashes cover word strings in cell or boundary record order with components adjacent.
Indexed cases reject `caseCheck --time`.

An invalid updated state stops the run and reports the step and cell. With `--output`, this can leave a
partial directory. The [run manifest](run-output.md) marks a completed run.

## Errors

Invalid input stops the load with one message. The message starts with the JSON path, for example:

- `$.constants[1].name: duplicate constant 'a'`
- `$.initial_condition.u: offset 4: y is reserved for 2D cases and is not available in 1D`
- `$.time.steps: steps is only allowed with the fixed policy`
- `$.mesh.grading.expression: nodes must be strictly increasing (node 3)`
- `$.initial_condition.u: non-finite value at cell 1, the cell center (x = 0.375000)`
- `$.initial_condition.pressure: pressure must be positive at cell 2, Gauss point 1 (x = 0.625000)`

## Tests

`python3 scripts/test_case_file.py -v` runs `caseCheck` (build it first). It covers the parser, an independent Python
evaluator of the same grammar, the schema, mesh formulas, the
Gauss-Legendre table, polynomial exactness, composite convergence on a step, Euler admissibility errors and the
Euler density wave.
