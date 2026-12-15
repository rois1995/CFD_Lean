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
| [11. Exact-real and Float claims](../roadmap/PRINCIPLES.md#11-exact-real-floating-point-and-optimized-results-are-different-claims) | Distinguish the conditional real reference and native arithmetic discrepancy. The quantitative runs measure certificate bounds and cost. |
| [12. Reference mode](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added) | Retain accepted machine paths and compare against an independent rational or outward dyadic evaluator. |
| [14. Provenance](../roadmap/PRINCIPLES.md#14-a-formally-meaningful-run-needs-provenance) | Bind the request, case, executable, qualification, stage outputs, method, parameters and emitted bound in the result. |
| [15. Error sources](../roadmap/PRINCIPLES.md#15-distinguish-implementation-discretization-and-modelling-error) | Certify arithmetic against a discrete reference on decoded inputs. The certificate concerns arithmetic error at each tested resolution. |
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
against observed or reconstructed native states in the same order
for each positive step. Number output slots 1 through 5, with slot 0
the input. Slots 1, 2 and 4 are the three Euler outputs, and slots 3
and 5 are blends. The existing driver visits FE input slots 0, 1
and 3 with legacy ordinals 1, 2 and 3. Those ordinals are separate
from the five output slots.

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

The existing `burgers-muscl-dyadic` method carries interval enclosures
through all five SSPRK3 instructions and provides componentwise prefix
bounds at precision 80. Preserve its method, precision and outputs.
Reuse the precision-polymorphic `directAuditedMusclStep_fits`,
`auditedMusclFE_related` and `audit` for van Leer. Use their existing
interval FE action and prove that the labelled observation exposes the
same intermediate enclosures. The new method adds weighted L1 bounds,
stage records, fixed precision 96 and native qualification to this
shared arithmetic. The existing first-order
restart or FP3 contraction arguments supply no hypothesis about MUSCL or
WENO. Carry real state enclosures across every ordered tableau
instruction without resetting them to the native stage values. Stage
records compare against the corresponding observed native words. They
are not samples of independently chosen reference points.

Reuse the existing slope guard and relation. Audit the signed
van Leer guard `(uᵢ-uᵢ₋₁) * (uᵢ₊₁-uᵢ) > 0` on the actual
stage inputs using the existing operand order. The interval audit proves
which real branch is applicable. Reject a guard the audit cannot decide
and a real/native branch mismatch. This includes a real positive product
that the native multiplication rounds to zero. Opposite signs use the
nonpositive branch. The exact zero-slope positive control is restricted
to FE input slot 0 at prefix one, where the fixture inputs are exact
points. An interval whose guard straddles zero at a later slot must be
refused. A denominator interval containing zero, a nonfinite machine
word, a malformed frame, or an arithmetic resource failure fails the
checker with slot and prefix. Decoding a minimum normal or subnormal
word preserves its exact dyadic value under the qualified arithmetic
environment. Transfer max and absolute-value branches are covered by
outward interval operations.

Reuse the `uniformBurgers` profile and stage order for the selected MUSCL
route. Prove real enclosure and weighted discrepancy for the
intermediate FE/blend observations and final output of every accepted
step, including a prefix projection. The signed branch evidence,
positive width, stage step and blend witnesses must establish the
actual reference path. On each reconstructed native FE input use the
existing native face-radius selector. Decode that finite nonnegative
radius word and check the exact rational inequality
`decodedDt * decodedRadius / decodedWidth <= 1/2`. This is a separate
issuance guard and uses no tolerance. The driver still uses its
established floating stage guard and tolerance. No real CFL or
contraction premise is used by interval inclusion.

### HO64-RUN — Compiled case-file checker and issuance

Use the normal compiled `fv1d --case FILE --output DIRECTORY --guarantees FILE`
route. Add the optional `burgers-high-order-weighted-l1` guarantee
method. The version-1 method object requires the exact keys
`precision`, `width_budget`, `weighted_l1_budget` and `max_steps`.
Budgets are nonnegative rational strings accepted by the existing
budget grammar. Only precision 96 is accepted. Require a requested maximum of 1
through 128 steps, between 6 and 64 cells, finite positive saved
timesteps, one input row per cell and
exactly five reconstructed output slots per recorded step. Stop
collecting once the request or resource cap is exceeded and fail
closed. Keep the optional method key outside the pinned `Family`
type, as with `a-priori`. Eligibility binds one of
`burgers-muscl-vanleer-ssprk3` or `burgers-weno-js5-ssprk3` to the decoded
case. The versioned result carries the selected method, ready or refused
disposition, request and case digests, executable and qualification
digests, width and regularization words, and observed steps with ordered
stage records. A successful record carries every prefix bound, a failed
record carries the first failing prefix and instruction when applicable.
Preserve existing request semantics, manifest fields, certificate paths
and flags. Capture only the authoritative initial state, each saved timestep,
input and successor from the existing callback. Keep the callback and
`SavedStep` signatures. Reconstruct the five output slots with the
same shared native physics through `runTableau.evaluate`. Label slots
1 to 5 as reconstructed. Require bit-exact equality of slot 5 with the
actual saved output and of each captured input with the previous saved
output. Bind reconstructed slots to the actual evaluated operation
sequence under the faithful-native-execution assumption. For an
independent replay of emitted slot words, require exact word-for-word
agreement at each reconstructed slot, including slot 4 (FE3). The
checker invocation occurs only for a matching request.

The native trust boundary includes the compiled kernel and verified
checker, faithful representation and capture of finite binary64 words,
runtime rounding and subnormal mode, toolchain and non-contracted
arithmetic. A development fixture record authorizes only the isolated
test executable. The administrator-owned record lives at
`/usr/share/cfdlean/ho-binary64-qualified/<variant>/<executable-sha256>.json`.
Use the variant and exact `method` field
`burgers-muscl-vanleer-ssprk3` for van Leer or
`burgers-weno-js5-ssprk3` for WENO-JS5. The same executable can have a
separate record for each variant. Its version-1 JSON fields are `schema_version`, `executable_sha256`,
`method`, `checker_theorem`, `scientific_revision`, `target`,
`lean_toolchain`, `compiler_sha256`, `runtime_sha256` and
`compiler_flags`. Use `linux-x86_64-sse2-le`,
`leanprover/lean4:v4.36.0` and
`["-ffp-contract=off", "-fno-fast-math"]`. The two checker theorem
values are
`CFDLean.Exec.FV.Contracts.HighOrderBinary64.muscl_record_sound` for
`burgers-muscl-vanleer-ssprk3` and
`CFDLean.Exec.FV.Contracts.HighOrderBinary64.weno_record_sound` for
`burgers-weno-js5-ssprk3`.
Pin each expected `scientific_revision` to the earlier commit in its
implementation stack that first supplies that checked theorem and
its exact binding, after the proof commit and before enabling issuance.
The adapter embeds the two pins, so the record alone cannot select a
different scientific revision. Check the executable digest against
the running binary. The compiler and runtime digests are validated
as lowercase SHA-256 metadata attested by the fixture builder or the
distribution authority. They do not replace the executable digest.
Reuse the existing environment predicate and SHA-256 primitives; the
pinned FP3 loader retains its scope and sources. Fail closed if qualification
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
by nonzero denominator intervals. The unguarded Burgers WENO path
in `fv1d` does not use Euler's admissibility fallback. Cover its finite
checks and the selected flux branches. Opt-in Zhang–Shu scaling is
a separate production route and remains outside this certificate.

## Executable crosswalk and pins

| Evidence source | Role |
| --- | --- |
| [Outward arithmetic](../CFDLean/Exec/E1/DyadicInterval.lean) and [relations](../CFDLean/Exec/E1/DyadicRelation.lean) | Proved containment after arithmetic primitives and rational decoding |
| [Existing interval limiter](../CFDLean/Exec/E1/IntervalLimiter.lean) and [shared limiter adapter](../CFDLean/Exec/E1/SharedIntervalLimiter.lean) | Existing van Leer sign and stage inclusion results |
| [Tableau](../CFDLean/Exec/FV/Tableau.lean) and [driver stage binding](../FV1DDriverStages.lean) | Five shared output slots, three driver FE input visits and aligned native replay |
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
  native maximum 128 steps and 64 cells, and both width and weighted
  discrepancy budgets `1/274877906944`. Each positive control must
  take at least four steps, complete with every stage and prefix
  covered, record a finite upper bound within budget and advance its
  initial state. Report the measured time and bound widths on each
  resolution. The cap sets a useful positive threshold. A separate
  exact boundary control repeats the request at the largest issued
  weighted upper bound and at half that bound, with the original
  width constraint. The former must issue and the latter must
  reject for error budget. Require a positive largest bound on the
  smooth fixture to make the boundary control discriminating.
- The checker-level rational fixture supplies eight periodic cells of
  width `1/8`, timestep `1/1024` and initial means
  `[1, 9/8, 5/4, 11/8, 3/2, 19/16, 17/16, 7/8]`.
  Use `epsilon = 1/32768` for WENO. Independently evaluate all
  five real slots of one MUSCL tableau and at least the first real
  FE slot for WENO with exact fractions. For the smooth and extrema
  8-cell demonstrations use an independent 160-bit outward evaluator
  through every stage of both reconstructions. The exact states must
  lie in the reported enclosures on the rational check. For the
  independent outward check, let `Eᵢ` be the independent interval for
  cell `i`, `oᵢ` its observed word decoded exactly, and `B` the issued
  bound at that stage or prefix. The replay passes when
  `dx * Σᵢ max_{x∈Eᵢ} |oᵢ - x| <= B`. A soundness failure requires
  `dx * Σᵢ min_{x∈Eᵢ} |oᵢ - x| > B`. Between those conditions the
  replay is inconclusive and cannot satisfy the positive qualification
  check.
- The unchanged request on the wrong case or with a missing or swapped
  qualification must be unavailable. On the smooth trace, change
  one binary64 word by one representable value in the saved
  successor of prefix one, separately from a replay corruption
  at reconstructed FE3 output (slot 4) of prefix two. Require a
  bit-exact `word-binding` failure at the changed comparison,
  independent of the numerical budget.
- Run the exact-zero FE input audit on eight means
  `[1, 1, 1, 17/16, 9/8, 5/4, 19/16, 7/8]` at initial slot 0.
  Nonzero slope signs of both kinds occur in the rational fixture.
  The undecidable-sign control supplies the checker with predecessor
  `0`, owner `1/2` and successor interval
  `[1/2 - 2^-20, 1/2 + 2^-20]`, with the other five cells equal
  to owner. This must refuse at the labelled FE audit. The
  subnormal-decoding control uses the least positive word
  `0x0000000000000001`. The checker-level eight-cell van Leer fixture
  starts from `[0, 2^-600, 2^-599, 0, 0, 0, 0, 0]` and checks cell 1
  at prefix 1, FE input slot 0 (output slot 1). The native product
  underflows to zero despite a positive real product. The p96
  enclosure includes zero, and this fixture must refuse with
  `undecided-sign`. A separate checker-level guard test supplies
  a proven positive product of `1/16` and an injected nonpositive
  native guard classification, which must refuse with `branch-mismatch`.
  The checker-level WENO edge test uses all widths
  `1/8`, all means `1` and deliberately zero epsilon, which
  yields an undefined weight division. The compiled case reader
  separately refuses that epsilon with exit 1 before output.
- The native overflow case uses van Leer MUSCL Rusanov SSPRK3
  with eight means `1e200`, one fixed step at planning CFL `1/32`
  and cap `1/2`. Finite input words
  produce a nonfinite update and the driver must stop with exit 2
  and no completion manifest. For a known later-stage CFL stop,
  use eight alternately `1` and `-1` means with van Leer MUSCL
  and SSPRK3, fixed one step, planning CFL `9/8` and cap `6/5`.
  The first FE output has magnitude `5/4`, so the second FE input
  fails the existing native CFL stop with exit 2 and no completion
  manifest. Independently test the stricter certificate cap with
  the same van Leer route, eight means sampled from
  `1 + sin(2*pi*(x+1/64))/128`, one fixed step at planning CFL
  `3/4` and driver cap `1`. The driver completes with exit 0.
  The checker must report `stage-cfl-cap` at prefix 1, FE input slot
  0 (output slot 1), using the exact rational test on the decoded
  radius, width and step. Perform the cap comparison before the
  interval action at that FE slot. A replay whose step-two slot-four
  word fails the exact comparison gives a checker refusal within its
  completed-run record. Native solver stops and completed-run checker
  refusals have different outputs.
- Run the retained native certificate and FP3 replays, the existing
  comparators and the comparators for the new trusted claims. Keep old
  record formats and unsigned production releases unchanged with
  respect to these new optional methods. Obtain an independent
  cumulative ACCEPT and all required hosted jobs on the exact candidate.
