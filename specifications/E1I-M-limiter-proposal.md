# E1I-M proposal for uniform Burgers MUSCL trajectory certification

**Status: proposed for independent freeze review.**
Extend the [accepted E1I-B checker](../references/E1I-B.md) to the uniform periodic Burgers MUSCL kernels
for all six E0c limiter choices, including the unlimited central slope. Acceptance bounds arithmetic
discrepancy relative to the exact-real discrete trajectory at the represented inputs.
The [draft result map](E1I-M-results.json) pins the sources and the
[independent oracle](../benchmarks/ReviewCases/e1im_muscl_oracle.py).

## Kernel and arithmetic scope

Pin the merged E1I-B snapshot `4f45bbad0af866ce6d20ab509aa3ad08188985c8` and Lean v4.36.0.
The three target steps are `CFDLean.Exec.limiterEulerStepArray`, `limiterSsprk2StepArray`
and `limiterSsprk3StepArray`. Reuse `burgersStep_dispatch` for the FV1D-U machine binding.
The real instances of these kernels give the reference, with the accepted E0c refinements
identifying the discrete schemes. Keep the kernel association and operation order, periodic
indices and stage inputs. Graded or explicit widths, WENO, Euler, and 2D are outside scope.
[Limiter kernel](../CFDLean/Exec/LimiterKernel.lean) · [Real refinement](../CFDLean/Exec/LimiterRefinement.lean) ·
[FV1D-U dispatch](../CFDLean/Exec/FV1DUnifiedSSP.lean)

Use E1I-B at precision 80. The checker inherits `1 ≤ N ≤ 4096`, `1 ≤ K ≤ 256`, `N·K ≤ 262144`,
the endpoint magnitude cap `2^1024` and the nonnegative rational budget limits of 2,048 bits per
numerator and denominator. Decode the initial cells, uniform `dx > 0` and each actual `dt ≥ 0` as exact
singletons. Each FE stage of a step uses the same recorded `dt`. SSPRK2 uses exact half weights.
SSPRK3 uses enclosing dyadics for the exact `3/4, 1/4, 1/3, 2/3` weights, with the E1S machine-word
pins used on the binary64 path. Check the SSPRK2 half word `3fe0000000000000`.
Use the already verified total `abs` and `max` hulls at the Rusanov speed site.

## Limiter inclusion and branch audit

Reuse the [E1M operation inventory](E1M-limiter-proposal.md#exact-operation-inventory).
At each FE input enclosure, `limSlopeAt` uses `a = u[i] - u[prevIdx i]` and
`b = u[nextIdx i] - u[i]`. Use E1I-B's outward-rounded operations throughout.

| Limiter | Required inclusion and guard handling |
| --- | --- |
| none | Enclose the central slope `(a+b)/2`. |
| minmod | Compose the existing `Scalar.minmod` expression with the total hulls for min and max. |
| mc | Enclose the nested minmod and central-slope expressions, with the existing association. |
| superbee | Enclose both minmod inputs and use E1I-B's `maxmodSame` inclusion. |
| van Leer | Use the strict product guard below. In the positive branch use the guarded division for `2(a*b)/(a+b)`. |
| van Albada | Use the same strict product guard. In the positive branch use guarded division for `(a*b)*(a+b)/(a*a+b*b)`. |

For each van Leer or van Albada FE stage, audit the interval product `P` of the same two
rounded differences for **every** owner cell. Use `positive P`: take the positive branch if
`P.lo > 0`, take the zero branch if `P.hi ≤ 0`, and reject with `undecided-sign` otherwise.
An absorbing arithmetic error when forming the guard also rejects. The guard audit must
precede any Boolean `ScalarSign.isPos` evaluation of that stage. Prove the audit covers
both faces of every update, including the wrapped and coincident indices. Both face
reconstructions use the owner slope, so an audit at each owner covers repeated uses of
the same product. The resolved guard agrees with every exact state in the stage enclosure.

Use a pure, scoped `ScalarSign (Eval p)` instance that returns `decide (0 < d.lo)` on
`x.result = .ok d` and false on an error. For a successful audit, prove that at every owner
`i` and for all real `a, b` in the respective difference enclosures,
`isPos (a_i * b_i) = decide (0 < a*b)`, where `a_i, b_i` are the interval differences as
`Eval p` values. The audit evaluates the identical deterministic `Eval` product expression
that the kernel recomputes. Invoke the existing FE kernel at every stage and use the accepted
`axpby` blends. Prove the audited FE and SSP compositions match the respective kernel
structures upon success. Require division denominators to exclude zero throughout the interval.
The exact guards are determined from the enclosure, and native word binding uses the actual
Float kernel outcomes independently. An undecided guard can reject a widened plateau.

Reuse E1I-B's absorbing error and generic trajectory checker. The contract permits adding
the `undecidedSign` constructor to its failure type so the existing trace loop returns the
reason and prefix. Preserve the existing failure meanings, checker behavior and accepted
theorem types. The result map identifies that source at the reviewed baseline. The only
allowed edit to a file in `interval_baseline_sha256` is one appended constructor line,
`  | undecidedSign`, in `CFDLean/Exec/E1/DyadicInterval.lean`. The implementation verifier
must require that deleting that exact line restores the pinned bytes and must check every
other interval baseline digest as-is. The accepted E1I-B entries in `evidence/raw-types.json`
must stay byte-identical. Extend existing exhaustive failure matches for the new constructor
while preserving every existing reason string.

## Run evidence

Accept the paired nonnegative rational limits in the case-only interface from
[FV1D driver amendment 3](FV1D-driver-amendment-3.md).

```text
fv1d --case FILE [--cells N] [--snapshot-every K] --output DIR --e1i-budget NUM/DEN --e1i-width NUM/DEN
```

Select scope from the resolved case using `model.name`, `mesh.grading.kind`,
`scheme.reconstruction`, `scheme.limiter` and `time.integrator`. The `--cells` override
replaces `mesh.cells` subject to the case resolver's validation. For paired requests on a
completed run, apply the first matching row below.

| Paired request on a completed run | Status | Reason |
| --- | --- | --- |
| `model.name = "euler"` with any mesh or reconstruction | `out-of-scope` | `requires-burgers-model` |
| `model.name = "burgers"` with `mesh.grading.kind` equal to `"widths"`, `"geometric"` or `"map"` | `out-of-scope` | `requires-uniform-mesh` |
| Uniform Burgers with `scheme.reconstruction = "first-order"` for any `time.integrator` | `out-of-scope` | `requires-muscl-reconstruction` |
| Uniform Burgers with `scheme.reconstruction = "weno-js5"` for any `time.integrator` | `out-of-scope` | `weno-out-of-scope` |
| Burgers with `mesh.grading.kind = "uniform"`, `scheme.reconstruction = "muscl"`, any of the six `scheme.limiter` choices and `time.integrator` equal to `"fe"`, `"ssprk2"` or `"ssprk3"` | `accepted` or `rejected` | Null on acceptance. On rejection use the checker's reason, including `undecided-sign` and `undefined-division`. |

For `mesh.grading.kind = "widths"`, `mesh.grading.values` supplies the explicit widths.
The driver also dispatches the geometric and mapped meshes on explicit widths, even when
their resolved widths equal those of a uniform mesh. For `scheme.reconstruction = "muscl"`,
the schema resolves an omitted `scheme.limiter` to `"none"`, the unlimited central slope.
The paired flags may coexist with `--e1-budget` and `--e1s-budget`. Each certificate evaluates
its own scope and budget independently. Supplying exactly one flag
is a usage error before the solver starts or creates the output directory. With only
`--e1i-budget` report `--e1i-budget requires --e1i-width`. With only `--e1i-width` report
`--e1i-width requires --e1i-budget`. With both flags and no output directory report
`--e1i-budget and --e1i-width require --output`. With neither flag the interval certificate
is absent.

Use the existing run-evidence writer and actual step callback.
A certificate covers the initial state and every executed successor word and timestep,
irrespective of snapshot frequency. Preserve the solver's numerical dispatch and stopping
behavior. Bound trace capture by the checker limits and record resource-limit rejection
if the completed run exceeds them.

Add `interval_trajectory_certification` to the existing version-1 manifest when the flags are
requested. Record model, reconstruction, limiter, integrator and mesh, contract revision,
claimed build revision, executable SHA-256, toolchain, precision, the two budgets, and
`accepted`, `rejected`, or `out-of-scope` status. Record the initial state and width words,
ordered step words, count and the maximum accepted cell bound and enclosure width. The
word encoding is the existing decimal-string encoding of unsigned binary64 words.
Use null maxima and a reason on rejection or out-of-scope requests. Record the failing prefix
when available. Keep the existing completion-marker behavior when the numerical solver stops
before producing a complete run.

For opted-in in-scope runs, use the existing full hexadecimal `CFDLEAN_REVISION` convention.
Evidence verification compares the claimed revision and executable digest with the independently
expected build identity, then checks scope and replay. A well-formed revision string is a
provenance claim. Record faithful compiled kernel and checker execution, agreement of native
Float with Float.Model, faithful word recovery and accurate build provenance as the trust
assumptions. Initialization and timestep selection supply inputs to the certificate.

Keep `--e1-budget` and `--e1s-budget` behavior and serialized payloads byte-identical to the
post-amendment-3 driver at `f380a64a615e035c7b071a01c9c461ffe8253057`. The result map's
`driver_revision` pins the driver and case resolution sources there. The kernel, interval
baseline and oracle dependency groups remain pinned at the merged E1I-B snapshot
`4f45bbad0af866ce6d20ab509aa3ad08188985c8`.
For baseline comparisons across development builds, substitute the same values only for the
actual executable hash and build-revision provenance fields before comparing bytes.
[Run format](../docs/guides/run-output.md) · [Case-file entry point](../docs/guides/case-files.md)

## Proposed results and controls

| ID | Obligation |
| --- | --- |
| E1I-M-1 | Prove limiter, reconstructed face and stage inclusion for all six choices, complete periodic guard coverage and agreement of each consumed real branch. |
| E1I-M-2 | Instantiate the generic trajectory checker for FE, SSPRK2 and SSPRK3. Acceptance binds the observed words and proves the real per-prefix cell bounds using the carried enclosures. |
| E1I-M-3 | Add the opt-in evidence for completed case-file runs. Its scope and build identity are checked, and rejected or unsupported requests produce explicit status. |
| E1I-M-4 | Run the compiled, independent replay and driver controls below. |

- Reuse the E1M signed state `[-2,-1,1,4,0,-3/2]` at `dx=3`, with `dt=[1/16,1/32]`.
  Accept every limiter and all three integrators. Check native words by independent operation-order
  binary64 replay. Independently iterate each method in exact rational arithmetic for each limiter
  and check inclusion and discrepancy per prefix and cell. For van Albada SSPRK3, check the
  first signed prefix in exact rationals, and use the signed two-cell state `[-2,1]` at the
  same `dx` and timesteps for the two-prefix exact check. Both original signed prefixes still
  get the independent native and enclosure replay. Use width budget `2^-56` and error budget
  `2^-44` for these fixtures.
- At `dx=1`, run two FE steps of `dt=1/8` on
  `[-5/8,-11/16,15/16,5/8,-15/16]`. For each guarded limiter, require acceptance and verify
  that the real products at cells 0 and 1 change from negative to positive after step one.
- At `dx=3` and `dt=1/4`, run three FE steps on the represented words of
  `[0.3,0.3,0.3,0.3,0.3,0.7]`. Require acceptance for the comparison-free limiters and rejection
  at prefix two for van Leer and van Albada. Both guarded limiters also accept two zero-width FE
  steps on `[1/2,1/2,1/2]` at `dx=1`, `dt=1/8`, exercising exact zero guards.
- Reuse the E1M underflow fixture `[0,h,2h,0]`, `h=2^-540`, `dx=h`, `dt=1/16`.
  Prove the fixture distinguishes the rounded and real signs using the independent replay.
  Require `undecided-sign` rejection at prefix one for each guarded limiter.
- In hosted CI, run `python3 benchmarks/ReviewCases/e1im_case_fixtures.py CASE_DIR` to
  generate the exact version-1 JSON inputs in [the fixture generator](../benchmarks/ReviewCases/e1im_case_fixtures.py).
  Run each `sine-LIMITER-METHOD.json` with `fv1d --case` and the paired flags. Each uses
  uniform Burgers MUSCL, nine cells, center-sampled `0.5 + sin(2*pi*x)`, two fixed steps,
  planning CFL `0.03`, stop CFL `0.9`, and `output.snapshot_every = 4`. The six limiter
  names are `none`, `minmod`, `mc`, `superbee`, `vanleer` and `vanalbada`. The three method
  names are `fe`, `ssprk2` and `ssprk3`. Use the same two budgets. Require complete
  accepted traces and independently replay each from its decoded initial words. Verify a
  wrong expected build revision and a tampered successor word.
- Exercise all four out-of-scope rows independently in CI. On completed runs require the
  following reasons and a null failing prefix.

  | File | Status | Reason |
  | --- | --- | --- |
  | `scope-first-order.json` (uniform first-order Burgers, SSPRK2) | `out-of-scope` | `requires-muscl-reconstruction` |
  | `scope-weno.json` (uniform Burgers WENO) | `out-of-scope` | `weno-out-of-scope` |
  | `scope-widths.json` (Burgers MUSCL, eight explicit widths of `0.125`) | `out-of-scope` | `requires-uniform-mesh` |
  | `scope-euler.json` (uniform Euler) | `out-of-scope` | `requires-burgers-model` |

  Check `default-limiter.json`, with `scheme.limiter` omitted, using both legacy
  certificate flags and the paired E1I-M flags in the same invocation. Require acceptance
  with limiter `none` and the two existing out-of-scope payloads. Test each missing-flag
  message and the missing-output message before output creation.
- Run `plateau-vanleer.json` and `plateau-vanalbada.json`, the uniform six-cell Burgers cases
  (`dx = fl(1/6)`) with center sampling of `if x < 5/6 then 0.3 else 0.7`, MUSCL and FE.
  Use three fixed steps, planning CFL `0.125` and stage stop CFL `0.9`. The initial radius
  is the represented `0.7`, so the planned timestep is `fl(fl(0.125*dx)/fl(0.7))`. The
  solver must complete and record certificate rejection with reason `undecided-sign` at
  prefix two. Report acceptance horizons and measured widths as empirical.

The checker uses interval inclusion throughout. The bounds concern arithmetic discrepancy against the
exact-real discrete trajectory. PDE and discretization error are outside the certificate scope.
