# E1E proposal for first-order Euler trajectory certification

**Proposed for independent freeze review.**
Extend the accepted [E1I-B interval backend](../references/E1I-B.md) and its trajectory checker
to the uniform periodic first-order Euler Rusanov path. The result bounds arithmetic
discrepancy relative to the exact-real discrete trajectory at decoded inputs.
[Draft result map](E1E-results.json) · [Independent proposal oracle](../benchmarks/ReviewCases/e1e_euler_oracle.py)

## Kernel identity and parameters

Pin develop `1cc3a42f38a24d7f77d655106a185441ac805ace` and Lean v4.36.0. The machine step is
`CFDLean.Exec.FV1D.eulerStep .firstOrder method (.uniform dx) gamma Float.sqrt valid dt`
as called by `fv1d --case` for Forward Euler or SSPRK3. The first-order path invokes
`eulerForwardEuler` with `stepArray` and the Euler model. SSPRK3 uses
`eulerSsprk3Step` with the original FE inputs and `eulerBlend`. Prove that the
`valid` argument is immaterial to this first-order kernel. The driver's validity and
CFL checks continue to control whether it completes a numerical run. The real reference
is the same discrete kernel with the real scalar operations and `Real.sqrt`.
[Driver](../FVMain.lean) · [Dispatch](../CFDLean/Exec/FV1DUnifiedSSP.lean) ·
[Euler model and face kernel](../CFDLean/Exec/FV1D.lean)

### Interval dispatch instances

Use the accepted `Scalar (Eval p)` and open the E1I-M scoped
`ScalarSign (Eval p)` instance in the new Euler interval module. The first-order
FE and SSPRK3 branches use neither the sign test nor the validity callback.
Provide a local `∀ n : Nat, OfNat (Eval p) n` instance whose value is
`⟨Interval.round p (n : ℚ) (n : ℚ)⟩`. This yields the exact dyadic singleton for
a natural number within the endpoint cap and the existing absorbing
`endpointLimit` result above that cap. Only the numeral `1` from
`euler 1 two gamma` is used in the scoped branch. The `two` and `half` values
and SSPRK3 coefficients come from the existing scalar instance.

Keep the new arithmetic, audits and dispatch equalities in new modules. The
pinned kernel, accepted interval baseline and existing refinements are preserved
byte for byte. The executable integration may update `FVMain.lean` and
`RunOutput.lean` against their pinned Git baselines. On the real side, refer to
the existing uniform Euler and SSPRK3 refinements when identifying the discrete
schemes.
[E1I-M sign instance](../CFDLean/Exec/E1/IntervalLimiter.lean) ·
[Sign class](../CFDLean/Exec/LimiterKernel.lean) ·
[Uniform Euler refinement](../CFDLean/Exec/FV1DRefinement.lean) ·
[Euler SSP refinement](../CFDLean/Exec/FV1DUnifiedSSPRefinement.lean)

Record conserved components as density, momentum density, and total energy density.
Start from singleton enclosures of the initial words. Decode and bind the actual uniform
width, each recorded timestep and the resolved `model.gamma`, `time.cfl` and
`time.cfl_max` as exact singletons. Require finite values, `gamma > 1`,
`0 < cfl ≤ cfl_max`, `dx ≥ 2^-24` and `dt ≥ 0`. Use the decoded gamma in every
pressure and speed. CFL inputs identify the run configuration. The recorded timestep is
the discrete step parameter, and no CFL stability assumption enters the discrepancy theorem.
The model uses `v = m/rho` and flux `(m, m*v+p, (E+p)*v)`. The face expression
is `half*(flux(L)+flux(R))-(speed(L,R)*half)*(R-L)`. The cell update subtracts
`(dt/dx)*(right_face-left_face)` from the old state.

Bind the represented constants 1, 2 and half in the native kernel, and use the accepted
E1S coefficient word pins for SSPRK3. Enclose the real Shu–Osher coefficients by outward
rounding where required. The initial evaluator and timestep planner supply inputs.

Use precision 80. For N cells and K steps require `1 ≤ N ≤ 1024`, `1 ≤ K ≤ 256`
and `3·N·K ≤ 262144`. The latter bound counts flattened component steps in the
generic E1I-B checker. Reuse its endpoint cap `2^1024`, finite-word checks and
nonnegative rational budget limits, strictly smaller than `2^2048` in numerator magnitude
and denominator. Uniform Burgers, Euler SSPRK2, Euler MUSCL and WENO, explicit or graded
widths, 2D and other fluxes are outside this certificate scope. FE and SSPRK3 are the initial
qualification targets. The SSPRK2 stage composition and coefficient binding remain
a separate qualification obligation.

## Endpoint admissibility and square root

Audit density and pressure for every cell of each interval FE input before the stage
evaluates fluxes or wave speeds. Require the density interval's lower endpoint to be
at least `delta = 2^-24`. Use this guard before evaluating the interval pressure
`(gamma-1)*(E-m*m/(2*rho))` in the same association as the pinned kernel. Require its
lower endpoint to be at least `delta` as well. The two inequalities certify strictly
positive density and pressure for every real state in the Cartesian enclosure. Each
periodic face uses two audited owners, including wrapped and coincident indices. The
first state, first Euler successor and three-quarter/one-quarter blend are the three
audited FE inputs for SSPRK3. The admissibility claim applies to audited FE inputs.
The checker establishes these conditions directly. FVP provides exact-real positivity
context under its local CFL.
[FVP](FV1D-positivity.md)

The fixed margin is a qualification condition for the reported full-enclosure
admissibility claim, expressed in the decoded case's units. It is not scale invariant.
For example, rescaling the density wave's conserved fields by `10^-8` triggers
the margin check. The density and width floors bound the magnitude of the
pre-rounding quotient of a capped numerator by `2^1048` and its scaled endpoint
by `2^1128` at precision 80. The pressure floor specifies a uniform positive
pressure buffer for the audited states. The arithmetic endpoint cap still applies
after rounding.

Reuse the interval division that requires exclusion of zero. The divisors in this
scope are `dx`, `rho` and `2*rho`, each bounded below by `delta` at its use.
At each endpoint enclose the sound-speed radicand `gamma*p/rho`. Reject if its
computed lower endpoint is negative. At precision p let `S = 2^p`. For a nonnegative
rational endpoint `z`, use the integer square root of `floor(z*S^2)` to propose
the lower grid numerator. For the upper numerator use the corresponding integer root
at `hi`, incremented unless its square equals `hi*S^2`. Before accepting the dyadic
result, check `0 ≤ l ≤ u`, `l^2 ≤ lo`, and `hi ≤ u^2` exactly and check the
endpoint cap. Prove from these checks and real square-root monotonicity that
`l ≤ sqrt(x) ≤ u` for all real `x` enclosed by `[lo,hi]`. For p = 80 the
pre-root scaled input is at most `2^1184` by the inherited cap.

Enclose `abs(m/rho) + sqrt(gamma*p/rho)` and the total maximum of the two endpoint
speeds. The resulting interval includes the real Rusanov speed at that face. Preserve the
ordered model flux, Rusanov face and cell update, including the original `dt/dx` order.
In the pinned toolchain `Float.sqrt` models `Float.Model.sqrt` and calls the native
`sqrt` externally. Faithful native execution and its agreement with the model are trust
assumptions. The square-root inclusion proof concerns the exact-real reference.
[Lean v4.36.0 Float.sqrt](https://github.com/leanprover/lean4/blob/v4.36.0/src/lean/Init/Data/Float/Float.lean#L468-L479)

## Trajectory certificate and failures

Instantiate the existing `FV1D.euler` model and `FV1D.stepArray` with interval operations
and the checked square-root callback. Use `eulerBlend` at the pinned SSPRK3 stage
inputs. Prove agreement with the first-order branches of the original dispatch. The
audited interval evaluation reuses the numerical kernel sources.
Reuse the generic checker via an adapter for arrays of three components per cell.
Prove the cell-major packing preserves size and coordinates through each step. The
successor trace is bound word for word to the pinned native kernel. At each accepted
prefix the enclosure contains the exact-real discrete successor. Carry that enclosure
to the next prefix. The reported width is the largest component interval width.
The discrepancy bound is the largest `max(|w-lo|, |w-hi|)` for a decoded observation
and its component interval. The result has no scalar L¹ contraction premise.

Reject invalid parameters, nonfinite words, shape or resource violations, word-binding
failures, undefined division, endpoint-cap violations and width or error budget violations.
Use `invalid-parameters` also for a failed density or pressure margin, or an invalid
square-root domain or squared-endpoint check, with the failing prefix. This reuses the
accepted failure type. Failures are absorbing through consumed scalar operations and
stage outputs. Prefix zero identifies setup failures such as bad gamma or width
and trace-resource rejection. At positive prefixes `invalid-parameters` identifies
an invalid recorded timestep or an audited state or square-root failure. The near-vacuum
fixture records a state failure at prefix one. Missing provenance
for an in-scope request is a usage error. Preserve the existing numerical solver's
completion marker behavior on native failure.

## Case-only run evidence

Accept paired `--e1e-budget NUM/DEN` and `--e1e-width NUM/DEN` with `--output` on
`fv1d --case FILE`, with the existing `--cells` and `--snapshot-every` overrides.
With one flag missing report `--e1e-budget requires --e1e-width` or
`--e1e-width requires --e1e-budget`, respectively. With both flags and no output
report `--e1e-budget and --e1e-width require --output`. Raise these errors before
the solver or output creation. The flags can coexist independently with E1, E1S
and E1I-M. Each existing payload retains its serialization, with only executable
hash and claimed revision substituted when comparing separate builds.

Select the first matching scope row after case resolution using `model.name`,
`mesh.grading.kind`, `scheme.reconstruction` and `time.integrator`. The driver
dispatches `geometric`, `widths` and `map` grading on explicit widths, including
cases with coincident resolved widths. The in-scope case fields are `euler`,
`uniform`, `first-order` and either `fe` or `ssprk3`.

| Request | Status | Reason |
| --- | --- | --- |
| Non-Euler model | `out-of-scope` | `requires-euler-model` |
| Euler with explicit widths | `out-of-scope` | `requires-uniform-mesh` |
| Uniform Euler with reconstruction other than first order | `out-of-scope` | `requires-first-order-reconstruction` |
| Uniform first-order Euler with SSPRK2 | `out-of-scope` | `requires-fe-or-ssprk3` |
| Uniform first-order Euler with FE or SSPRK3 | `accepted` or `rejected` | Null on acceptance. Otherwise the checker reason. |

Fixed step-count, fixed final-time and adaptive final-time schedules are in scope.
The checker binds each executed timestep as a singleton. An otherwise in-scope
zero-step run completes normally and records `rejected`, `resource-limit`, prefix
zero, because the checker requires a positive step count.

When requested, add `euler_interval_trajectory_certification` to the existing version-1
manifest. Record model, reconstruction, integrator and mesh, the contract revision, claimed
full build revision, executable SHA-256, toolchain, precision, margins and budgets,
parameter words `gamma_word`, `cfl_word`, `cfl_max_word` and `dx_word`, ordered
initial and step words, count, status, reason and failing prefix where applicable.
Each step entry carries its `dt_word` alongside the successor words. Record the
maximum width and maximum bound on acceptance.
Use decimal-string binary64 words in cell and component order. Capture executed steps
through the existing callback, independently of saved snapshots, with capture bounded
by the resource limits. Verify claimed build identity against an independently supplied
revision and executable hash before checking scope and replay. Use the existing full hex
`CFDLEAN_REVISION` convention. The trust assumptions are faithful compiled kernel and
checker execution, agreement of native Float with Float.Model, faithful word recovery
and accurate build provenance.

## Proposed results and controls

| ID | Obligation |
| --- | --- |
| E1E-1 | Verify outward square-root inclusion by squaring, strict full-enclosure admissibility, guarded division, and inclusion of the real Rusanov face speed. |
| E1E-2 | Refine the uniform FE and SSPRK3 Euler dispatch and specialize the generic word-bound trajectory theorem to all three components at every accepted prefix. |
| E1E-3 | Prove the resolved scope predicate and add the opt-in case-only evidence. Independently replay the trusted driver’s flag pairing, payload coverage and provenance. |
| E1E-4 | Run the compiled and independent controls and report empirical widths, bounds, horizons and timing. |

- Check exact square roots at `0` and `9/4`, outward endpoints for `sqrt(2)`,
  a negative interval lower endpoint, and the smallest positive binary64 input in the
  native square-root oracle. The oracle computes native square-root words by comparing
  exact squared midpoints, independently of the native square-root routine.
- Check inclusion and discrepancy in exact rationals for two FE and SSPRK3 steps on
  four copies of `(2, 1, 5/4)` at `dx=1/4`, `dt=1/32`, `gamma=2`, and one
  nonconstant FE step with alternating states `(2,1,5/4)` and `(4,2,5/2)` at
  the same parameters. Its exact successor alternates
  `(19/8,19/16,95/64)` and `(29/8,29/16,145/64)`. These step inputs have
  rational square roots.
- Check the admissibility equality at `rho=p=delta`, a pressure box that contains
  both physically admissible and inadmissible states, and a direct SSP stage rejection
  on two cells `(1/2,0,1/2)` and `(2,0,2)` with `gamma=2, dx=1, dt=2`.
  The first FE stage on the two-cell fixture evaluates successfully and the next
  audited input has a density enclosure strictly below zero in one cell. This is a
  direct kernel control independent of the numerical driver's CFL stop.
- Generate the case inputs with
  `python3 benchmarks/ReviewCases/e1e_euler_oracle.py --write-cases CASE_DIR`.
  The generator writes `e1e-{wave,shock,vacuum}-{fe,ssprk3}.json` with uniform grading,
  center sampling, first order, fixed steps, stop CFL `0.9`, and snapshot cadence 32.
  Use width budget `2^-48` and error budget `2^-38`. For each comparison, replay the
  actual decoded initial, parameter and successor words. The proposed density wave
  and shock cases must accept at the specified short horizons.

  | Case | N | K | gamma | Planning CFL | Center-sampled primitive fields | Expected outcome |
  | --- | ---: | ---: | ---: | ---: | --- | --- |
  | Density wave | 16 | 8 | 2 | 0.01 | `rho=1+x*x*(1-x)*(1-x)`, `v=1/4`, `p=1` | Accepted |
  | Periodic shock tube | 16 | 6 | 1.4 | 0.03 | `v=0`, `(rho,p)=(1,1)` for `x<1/2` and `(1/8,0.1)` otherwise | Accepted |
  | Near vacuum | 8 | 1 | 2 | 0.01 | `rho=p=2^-25`, `v=0` | Native completion, certificate rejection `invalid-parameters` at prefix 1 |

  The density profile extends periodically through its second derivative. The shock
  tube also has a discontinuity at the periodic seam.
- Exercise all four out-of-scope rows, the missing-flag and missing-output usage errors,
  a wrong expected revision, a nonfinite successor and a tampered energy word at prefix
  two. Check coexistence with a case using the E1I-M flag pair. Check complete trace
  capture even when only initial and final snapshots are saved.
- Measure both FE and SSPRK3 on the density-wave fixture at `(N,K)=(16,8)` and
  `(64,16)`, p = 80. Report first and maximum width, maximum discrepancy bound,
  checker time and actual outcome, with executable digest, revision, toolchain and
  runner. The oracle's timings, measured widths and accepted horizons are empirical.
- Add a production-CFL row using the same density wave at `N=16`, `K=24`,
  planning CFL `0.5`, stop CFL `0.9`, and the same budgets. Run both methods.
  Record the actual hosted outcome, failing prefix if rejected, and checker time with
  run and job provenance. The oracle rejects with `width-budget` at prefixes 19
  and 11 for FE and SSPRK3, respectively. These horizons characterize this fixture.
- Starting from the generated wave SSPRK3 case, generate `e1e-wave-zero.json`
  with fixed zero steps and require `resource-limit` at prefix zero. Generate
  `e1e-wave-fixed-time.json` and `e1e-wave-adaptive.json` with final time `0.001`
  and the corresponding fixed and adaptive policies. Expect both short runs to
  accept. Replay each using the actual `dt_word` from every step entry.

The proposal makes a claim about arithmetic discrepancy against the exact-real discrete
Euler trajectory at the represented inputs. The independent freeze precedes implementation.
