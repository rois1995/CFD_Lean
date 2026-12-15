# Weighted binary64 trajectory certificates for high-order periodic Burgers

Freeze the second workstream at develop baseline
`4f9b0391bd5a4ec30bbd7c8da9cc2fbe4c0dbcf2`. The
[result map](CONTRACTS-HO-BINARY64-results.json) binds the proposed stage,
trajectory, native issuance and WENO extension claims.
[Standing authorization](../reviews/Standing_Authorization.md) applies after
an independent scientific freeze of the exact proposal.

Reuse the shared [E1I-M interval rebindings](../reviews/KERNEL-UNIFY/U5-E1I-M-Acceptance.md),
[C2m manifest and norm bindings](../reviews/CONTRACTS/C2m-Acceptance.md),
[WENO exact-real executable refinements](../CFDLean/Exec/WenoRefinement.lean)
and the [accepted FP3 callback boundary](../reviews/CONTRACTS/FP3-RUN-Acceptance.md).
The [composability acceptance](../reviews/CONTRACTS/COMPOSABILITY-Acceptance.md)
establishes the executable configurations and their existing scopes.

## Principles compliance

| Principle | Application |
| --- | --- |
| [1. Statements and checked proofs](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof) | Bind real inclusion, the observed words, the weighted bound and emitted records to separate Lean statements and exact-type pins. |
| [2. Separate numerical layers](../roadmap/PRINCIPLES.md#2-separate-pde-semantics-discretization-execution-and-machine-arithmetic) | Interpret the same shared FV blocks over reals, outward dyadic intervals and binary64. Preserve the existing profiles and each operation order. |
| [4. Mesh and field](../roadmap/PRINCIPLES.md#4-keep-mesh-and-field-conceptually-distinct) | Decode the static periodic mesh separately from saved state words and reuse it at each stage. |
| [5. Geometry](../roadmap/PRINCIPLES.md#5-geometry-is-data-with-explicit-validity-assumptions) | Require the implicit uniform geometry and a positive finite decoded width in the new selector. |
| [7. Composable certificates](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable) | Compose local reconstruction, transfer, scatter and blend enclosure witnesses in the existing tableau. |
| [9. Geometry-aware reconstruction](../roadmap/PRINCIPLES.md#9-reconstruction-and-gradients-are-geometry-aware-components) | Evaluate the existing van Leer and WENO traces on their real native periodic stencil and width data. |
| [10. Time evolution](../roadmap/PRINCIPLES.md#10-time-evolution-is-more-general-than-one-fixed-explicit-step) | Replay the saved timestep words in the selected SSPRK3 tableau. Keep all other tableaus and scheduling as existing program behavior. |
| [11. Exact-real and Float claims](../roadmap/PRINCIPLES.md#11-exact-real-floating-point-and-optimized-results-are-different-claims) | Distinguish the conditional real reference, native arithmetic discrepancy and observed discretization study. |
| [12. Reference mode](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added) | Retain accepted machine paths and compare against an independent rational or outward dyadic evaluator. |
| [14. Provenance](../roadmap/PRINCIPLES.md#14-a-formally-meaningful-run-needs-provenance) | Bind the request, case, executable, qualification, stage outputs, method, parameters and emitted bound in the result. |
| [15. Error sources](../roadmap/PRINCIPLES.md#15-distinguish-implementation-discretization-and-modelling-error) | Certify arithmetic against a discrete reference on decoded inputs. Report spatial and temporal convergence separately. |
| [16. Stress tests](../roadmap/PRINCIPLES.md#16-stress-test-abstractions-with-concrete-milestones) | Exercise both reconstructions with smooth and extrema-bearing initial data, varied meshes and negative controls. |
| [17. Capability instances](../roadmap/PRINCIPLES.md#17-new-equation-systems-enter-through-capabilities-not-solver-clones) | Use the existing Burgers and Rusanov instances and add a certificate adapter for each reconstruction. |
| [18. Backend precision](../roadmap/PRINCIPLES.md#18-arithmetic-precision-belongs-to-the-execution-backend) | Check captured binary64 words, outward intervals and native environment without changing the execution backend. |

Follow the [geometry and reconstruction sequence](../roadmap/SEQUENCING.md#8-geometry-aware-multidimensional-gradients-and-reconstruction),
[arithmetic sequence](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic)
and [run provenance sequence](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode).
Reuse [the periodic mesh](../CFDLean/Exec/FV/Periodic1D.lean),
[reconstruction](../CFDLean/Exec/FV/Reconstruction1D.lean),
[the numerical kernel](../CFDLean/Exec/FV/Kernel.lean),
[the shared tableau](../CFDLean/Exec/FV/Tableau.lean) and
[the native driver binding](../FV1DUnifiedDriver.lean).
The work extends certificate witnesses and capture/report adapters. No new
mesh instance, numerical solver, flux law, alternate van Leer or WENO
operator, accuracy theorem, contractivity hypothesis or model is proposed.

## Claims and hypotheses

### HO64-REF — Discrete reference and comparison norm

The admitted path is one-dimensional periodic Burgers with implicit
uniform positive width, Rusanov transfer, SSPRK3, and either van Leer
MUSCL or WENO-JS5. The latter uses a finite positive decoded epsilon.
The case has no opt-in reconstructed invariant-domain check or scaling.
The mathematical reference starts at the binary64 initial words decoded
as exact rationals in the reals. Each FE instruction uses the real shared
block and the corresponding positive saved binary64 timestep decoded as
a real. Each blend uses the exact rational tableau coefficients. Compare
against the observed native states in the same order, including all
three Euler updates and both blend outputs per positive step.

The error is `dx * Σᵢ |observed[i] - reference[i]|`. The checker also
reports the enclosure width maximum. Use the existing accepted
[componentwise-to-weighted bound](../CFDLean/Exec/FV/Contracts/DyadicEvidence.lean)
to permit the finite bound `dx * n * maxCellError`. The accepted record
checks the requested weighted budget in exact rational arithmetic.
Prefix zero compares the decoded words with themselves. The reference
covers discrete evolution on the same initial words and timestep words.
Continuous initialization, timestep selection, PDE/discretization error,
nonuniform widths, Euler, HLL, other limiters or tableaus and
reconstructed-domain modes are outside this certificate scope.

### HO64-MUSCL — Outward interval inclusion and propagation

Use the accepted outward dyadic arithmetic and E1I-M reconstruction
audits, rather than a contraction recurrence. The existing first-order
restart or FP3 contraction arguments supply no hypothesis about MUSCL or
WENO. Carry real state enclosures across every ordered tableau
instruction without resetting them to the native stage values. Stage
records compare against the corresponding observed native words. They
are not samples of independently chosen reference points.

Reuse the existing slope guard and relation. Audit the signed
van Leer branch at the actual stage inputs. Opposite signs and exact
zero are admissible only on their stated branches. A sign interval that
does not determine the real branch and a mismatch with the native
branch must fail closed, unless a common enclosure is proved for both
applicable branches. A denominator interval containing zero, a
nonfinite machine word, a malformed frame, or an arithmetic resource
failure must be rejected with a stage and prefix. A minimum normal or a
subnormal is an exact dyadic input word. The runtime environment and the
word decoder must preserve its interpretation. Max/absolute-value
transfer branches are covered by outward monotone interval operations.

Reuse the `uniformBurgers` profile and stage order for the selected MUSCL
route. Prove real enclosure and weighted discrepancy for the
intermediate FE/blend observations and final output of every accepted
step, including a prefix projection. The signed branch evidence,
positive width, stage step and blend witnesses must establish the
actual reference path. Check native finiteness, stage CFL and the
accepted real stage rate envelope within the chosen cap. The interval
soundness argument does not assume numerical contraction or infer an
invariant interval from a stage CFL value.

### HO64-RUN — Compiled case-file checker and issuance

Use the normal compiled `fv1d --case FILE --output DIRECTORY --guarantees FILE`
route. Add the optional `burgers-high-order-weighted-l1` guarantee
method. The version-1 request supplies precision, width budget, weighted
L1 budget and maximum steps. Eligibility binds one of
`burgers-muscl-vanleer-ssprk3` or `burgers-weno-js5-ssprk3` to the decoded
case. The versioned result carries the selected method, ready or refused
disposition, request and case digests, executable and qualification
digests, width and regularization words, and observed steps with ordered
stage records. A successful record carries every prefix bound, a failed
record carries the first failing prefix and instruction when applicable.
Preserve existing request semantics, manifest fields, certificate paths
and flags. Capture the authoritative
initial state, each saved timestep, input and successor from the existing
callback. If intermediate machine frames are reconstructed, use the
same shared native physics and ordered tableau, verify the word-for-word
output and the full input chain, and bind the reconstructed stages to the
executed result under the explicit faithful-native-execution assumption.
The output identifies whether stage evidence is captured or reconstructed.
The checker invocation occurs only for a matching request.

The native trust boundary includes the compiled kernel and verified
checker, faithful representation and capture of finite binary64 words,
runtime rounding and subnormal mode, toolchain and non-contracted
arithmetic. A development fixture record authorizes only the isolated
test executable. Match the named method, checker theorem, scientific
revision, compiler and runtime metadata and the executable digest with
a version-1 record from
`/usr/share/cfdlean/ho-binary64-qualified/<executable-sha256>.json`.
Use the existing environment and digest primitives. The high-order
loader uses the separate record schema. The pinned FP3 loader retains
its scope and sources. Fail closed if qualification
is absent, mismatched or untrusted under the installed-record boundary.
Authentication and distribution of production records belong to the
distribution workstream. Preserve the original FP3 record and paths.

### HO64-WENO — WENO-JS5 stage and trajectory evidence

Extend the same checker and issuance interface to the native
`fv1d` WENO-JS5 Rusanov SSPRK3 path. Use the existing
[reflected five-cell stencil](../CFDLean/Exec/ReconstructedKernel.lean) and
[graded WENO evaluator at equal widths](../CFDLean/Discrete/Periodic/WenoStencil.lean)
with the driver-selected `fv1d` profile. Relate the shared candidate
polynomials, smoothness indicators, positive regularization,
normalized weights and FE/blend outputs by outward operations.
Require all actual divisions and the weight normalization to be covered
by nonzero denominator intervals. Inspect the active `fv1d` fallback and
finite checks. Cover every branch executed in this scope, or reject with
the stage-specific reason. Opt-in Zhang–Shu scaling is a separate
production route and remains outside this certificate.

## Executable crosswalk and pins

| Evidence source | Role |
| --- | --- |
| [Outward arithmetic](../CFDLean/Exec/E1/DyadicInterval.lean) and [relations](../CFDLean/Exec/E1/DyadicRelation.lean) | Proved containment after arithmetic primitives and rational decoding |
| [Existing interval limiter](../CFDLean/Exec/E1/IntervalLimiter.lean) and [shared limiter adapter](../CFDLean/Exec/E1/SharedIntervalLimiter.lean) | Existing van Leer sign and stage inclusion results |
| [Tableau](../CFDLean/Exec/FV/Tableau.lean) and [driver stage binding](../FV1DDriverStages.lean) | Five instruction labels and ordered native and real observations |
| [Native output callback](../FV1DUnifiedDriver.lean) and [manifest collector](../CFDLean/Exec/FV/Contracts/RunManifest.lean) | Actual execution, saved words, eligibility and native provenance |
| [Formal manifest evidence](../CFDLean/Exec/FV/Contracts/ManifestEvidence.lean) | Existing prefix serialization and weighted-bound interface |
| [FP3 run map](CONTRACTS-FP3-run-amendment-results.json) and [legacy C2m replay](../evidence/CONTRACTS/c2m-legacy-replay.json) | Existing first-order method scope, raw pins and historical output controls |

The implementation preserves the accepted FP3 scientific revision and
comparator targets. If a checked production source acquires a new
optional branch, provide an exact historical source projection for the
existing pinned path or use a separate adapter. Preserve accepted
mathematical types and default case bytes. Apply no-copy checks to
reconstruction, lift, transfer, scatter, mass and tableau. Independent
test oracles may implement separate arithmetic outside the trusted code.

## Acceptance checks

- The primary nonconstant positive fixture samples
  `1 + sin(2*pi*(x+1/64))/8 + cos(4*pi*x)/64` at cell centers.
  The second samples `if x < 3/8 then 1/2+x/8 else 1+x/8` and
  exercises extrema and a nonzero sign transition. Use 8 cells for both
  release controls and 8, 16 and 32 cells for the cost and enclosure
  measurements. WENO uses `epsilon = 1/32768`.
- Use the common final time `1/64`, fixed-final-time scheduling with
  planning CFL `1/32`, and stage CFL cap `1/2`. Use precision 96,
  native maximum 128 steps and 64 cells, enclosure width and weighted
  discrepancy budgets `1/67108864`. Each positive control must take
  at least four steps, complete with every stage and prefix covered,
  record a finite upper bound within budget and advance its initial
  state. Record wall time and maximum stage and prefix bounds on the
  three grids. Measurements are empirical and do not impose a
  schedule-independent cost or convergence claim.
- Use an independently implemented rational stencil/tableau oracle on a
  small dyadic one-step fixture and an independent 160-bit outward
  evaluator for all saved stage and prefix samples on the 8-cell
  demonstrations. Enclose decoded coefficients for the real oracle and
  decode saved native words directly. Compare actual distance and
  interval error bounds. Report absolute times and fixture provenance.
- Reject a zero or insufficient error budget, an altered trace word,
  a wrong reconstruction, timestep or integrator, and a missing or
  swapped qualification. Inject a mismatch into the fourth instruction
  of the second step of a valid trace and require first failure there.
  Include accepted signed-slope, exact-zero-slope and positive-weight
  controls, an undecidable sign or zero-denominator refusal, and native
  subnormal, overflow and stage-CFL controls. Exercise saturation and
  invalid inputs through the compiled driver or the same compiled
  checker invoked on captured words. Record which step, stage and
  representation each control tests.
- Run the retained native certificate and FP3 replays, the existing
  comparators and the comparators for the new trusted claims. Keep old
  record formats and unsigned production releases unchanged with
  respect to these new optional methods. Obtain an independent
  cumulative ACCEPT and all required hosted jobs on the exact candidate.
