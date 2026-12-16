# F6 · Long-horizon periodic trajectory certificates

Request independent FREEZE of F6A–F6D on develop
`5bcdcfdd5796062bbc7439851eb4c9972401ee3e` and tree
`526632c46e94aa5bf38caff2174b8a0c82264c1e`. See the
[result map](CONTRACTS-FV-LONG-HORIZON-results.json) and
[acceptance matrix](CONTRACTS-FV-LONG-HORIZON-matrix.json).
The minimum is one uninterrupted exact-discrete reference from the
decoded binary64 state at time zero through at least 1,000 observed
Burgers steps and 100 observed Euler steps, with a nonconstant run
for each model and at least one MUSCL or WENO path retaining high order.
A complete minimum run must exercise generation, checkpoint, resume and
ordered verification from an isolated production-mode installation.

The [F5 implementation](../reviews/CONTRACTS/FV-Qualified-Release-Acceptance.md),
[v0.4.0 source promotion](https://github.com/rois1995/CFD_Lean/pull/373)
and [realignment](https://github.com/rois1995/CFD_Lean/pull/374) were accepted.
The actual tagged unsigned bundle passed exact native replay, isolated
installation and independent acceptance in private staging. The owner
explicitly suspended private distribution for F5 and subsequent releases on
2026-12-15. All technical, isolated-installation, CI and independent-review
gates remain required.

## Principles compliance

- [1, statement and proof](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof)
  and [7, composable certificates](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable).
  Reuse the established per-stage refinement. Prove the relation from the
  ordered list of segments to a single real trajectory through the inherited state.
- [10, time](../roadmap/PRINCIPLES.md#10-time-evolution-is-more-general-than-one-fixed-explicit-step).
  Keep distinct the exact sum of decoded steps and the native clock word.
  Restart fixed-step SSPRK3 only at a completed step and preserve the clock,
  next step number, step size and recorded run options.
- [11, claim layers](../roadmap/PRINCIPLES.md#11-exact-real-floating-point-and-optimized-results-are-different-claims),
  [14, provenance](../roadmap/PRINCIPLES.md#14-a-formally-meaningful-run-needs-provenance)
  and [15, error sources](../roadmap/PRINCIPLES.md#15-distinguish-implementation-discretization-and-modelling-error).
  Keep native trace comparison and the proof over decoded data visible, with
  executable, case, scientific and checker identities. Discrete and PDE error
  have separate scope.
- [17, shared capabilities](../roadmap/PRINCIPLES.md#17-new-equation-systems-enter-through-capabilities-not-solver-clones)
  and [18, backend precision](../roadmap/PRINCIPLES.md#18-arithmetic-precision-belongs-to-the-execution-backend).
  Reuse ordinary Rusanov, reconstruction, FE updates and SSPRK3 ordering.
  Extend observation, persistence and checker state only. The new mode uses
  binary64 solver words and explicitly bounded outward verifier arithmetic.

Apply the [machine arithmetic](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic)
and [run provenance](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode)
sequencing. There is no new model, mesh family, limiter, flux or time integrator.

## Claims and hypotheses

### F6A · Baseline and trace crosswalk

Reproduce the accepted [HO64](../reviews/CONTRACTS/HO-BINARY64-Acceptance.md),
[MD64](../reviews/CONTRACTS/FV-Multidimensional-Acceptance.md),
[E1S](../references/E1S.md), [E1W-B](../references/E1W-B.md) and
[E1W-E](../references/E1W-E-study.md) controls. Use the archived parameters
and independent comparisons. Record native versions, branches, stage slots,
step count, exact decoded time, method, cells, norm and measured cost.
The 64-cell shock FE 192-bit E1W-E control is expected to accept 530 steps
with its original Python metric and data. A discrepancy fails the historical
baseline until reconciled with the archive. Keep the 210-bit historical sizing
run separate. The archived runs do not count as F6 native certificates.

Reuse the HO64 and MD64 slot, FE branch and timestep payload definitions.
The current MD64 collector reproduces intermediate slots from the saved input.
F6 captures the values returned by the existing ordered tableau as the
solver advances, including the two blends, and records branch choices where
the existing spatial action consumes them. Re-evaluation is an independent
comparison. F6 adds case-sourced uniform Burgers capture to fv1d. The old
`--md64-trace` eligibility and payload retain their current scope.

### F6B · Segment composition and resume

For every admissible fixed-periodic case, every finite nonempty ordered
prefix of saved segments, every accepted state bound and every step with
positive finite decoded dt, the reference is the exact discrete
SSPRK3 trajectory starting at the decoded original state and using that
ordered list of decoded timesteps. The conclusion covers each checked stage
and the final reference enclosure. In Euler the checked density and pressure
floors apply to the six real saved slots of every accepted step. The stage
checker retains the audited domain and branch conditions for used face
reconstructions. Euler segment proofs carry the explicit saved-slot margin
conclusion of the current one-step theorems instead of projecting it away
as the earlier prefix theorems do.

A segment consumes the inherited enclosure, saved native word frame,
global step/slot order and both clocks. Its successor inherits its final
enclosure and observed final words. The zero-start enclosure is built
from the genesis words only. Prove by induction a single-reference inclusion
and preserve the stage bounds when lists of segments are flattened. Verify a
fresh run by replaying the native observations with the same executable,
original case and schedule through the normal driver. A supplied checkpoint
is untrusted input. Reestablish its prefix by checking valid predecessors
from genesis before it may supply verifier state in a new process.
The runtime compares saved and reconstructed evidence. Hashes bind bytes
and detect mismatches. Hash equality is outside the mathematical theorem.

The versioned manifest binds exact case bytes, geometry and cell order,
requested and dispatched method, executable/checker identities and plan.
The segment metadata carries predecessor digest, global start and end,
clock words, exact time sums, input/output frame identities and all stage
words and applicable effective branch tags. Use offset half-open step ranges
with stage slots numbered 0–5. Reject missing, empty, duplicate and reordered
segments, broken time or word continuity, forged radius or endpoint,
truncation, mismatched digest and precision beyond the cap. A verified
partial prefix may be reported with its first refusal and is distinct from a
complete requested run. A capture or resumed capture has status
`unverified` until the native replay and the proof-backed sequence
verification pass. Controls include consistent forged words and a
zero-radius checkpoint with all affected hashes recomputed. The input
format is untrusted at both preflight and solver restart.
Write an interrupted segment outside the committed
chain and publish it atomically only after the complete segment is saved.
The previously published checkpoint must remain usable after an interrupted write.

### F6C · Stability and precision

Use [Crandall–Tartar, propositions 1 and 3](https://doi.org/10.1090/S0002-9939-1980-0553381-X)
only under the accepted order, conservation and domain premises in
[RestartGuard](../CFDLean/Exec/E1/RestartGuard.lean) and
[ShadowBurgers](../CFDLean/Exec/E1/ShadowBurgers.lean).
Reuse the weighted L1 radius recurrence for supported first-order uniform
Burgers when the same flux, centered state, step and domain obligations hold,
including the existing cap `4 A dt <= dx`. Report a shadow stage only with
a sound equivalent per-stage bound and otherwise refuse that mode.
Absolute interval errors are outward bounds relative to the original reference.
CFL rates use the existing audited normalizations. Euler and higher-order
Burgers use interval containment with checked branches. There is no
contractivity assumption for either Euler or WENO.

Compare direct intervals, shadow-center residuals, the checked scalar
weighted bound and the characteristic E1W-E basis. Before using a new basis
in an accepted record, prove its outward image and inverse reconstruction
enclose the inherited set, including finite/invertible matrices and all
rounding in changes of coordinates. A versioned experimental comparison can
report a measured bound with its scope when these premises are not established.
For precision increases, recompute the failing segment from the last verified
enclosure with outward promotion of that enclosure. If the inherited width
prevents progress, recompute verified predecessors from genesis at the higher
precision, recording the replacement chain and costs. No precision downgrade
or reset to point data at a boundary.

For a native word `x` and an enclosure `[l,u]`, the lower bound on
discrepancy is `max(0,l-x,x-u)` and the upper bound is
`max(|x-l|,|x-u|)`. Use the nonnegative volume-weighted sum for the
L1 lower and upper bounds, and the maximum for component bounds.
A numerical failure requires the lower bound to exceed its maximum
or the upper bound to be below a required minimum. An overlap is
inconclusive and eligible for a precision retry. Width above the
allowed enclosure width alone is inconclusive. Apply two-sided
classification also to CFL upper limits, density/pressure lower
limits and sign branches. Exact equality with the required inclusive
limit passes. A branch proved different from the observed native choice
returns exit 1 with `native-branch-mismatch`. An undecided branch returns
exit 3 with `interval-inconclusive`. Legacy HO64 and MD64 refusal policies keep their existing
semantics. The new checker retries overlap cases even when the previous
implementation would have returned a one-sided budget refusal.

[FloVer](https://arxiv.org/abs/1707.02115v2) motivates untrusted numerical
witnesses with separately checked interval operations. [Boldo et al.,
sections 5–6](https://arxiv.org/abs/1212.6641v3) distinguish stability,
roundoff and approximation. Neither supplies a theorem for the Euler or
high-order operators in this proposal. Reuse the codebase's own bounds.
Use [Crandall–Majda](https://doi.org/10.1090/S0025-5718-1980-0551288-3)
and [Vila, lemma 2.1, pp. 275–276](https://www.numdam.org/item/M2AN_1994__28_3_267_0/)
as scope checks on the monotone scalar argument. The latter requires a
max-closed set and integral preservation before using the equivalence. The newer
[FloatLib v2](https://arxiv.org/abs/2609.19352v2) (4 December 2026) describes
additional arithmetic and compiled/reference equivalences. F6 keeps the
repository dependency pins and imports no new FloatLib API.

### F6D · Fixed campaign and acceptance matrix

Use Linux x86-64 little endian, binary64, Lean v4.36.0, the pinned compiler,
SSE2, round to nearest and existing no-contraction/no-fast-math build
controls. Use Rusanov/SSPRK3, WENO epsilon `1/32768`. Use five-point
Gauss sampling for smooth profiles and center sampling for step data.
Every time step is the same exact dyadic word within each row. Store it
in `segmented_certificate.fixed_dt`, a positive rational string that must
decode back exactly from its finite binary64 value. Pass that word and
the explicit `time.steps` to the shared fixed-step Plan. Use `time.cfl=1/4`
for the planned-CFL observation and `time.cfl_max=1/2` for the stage stop
threshold. Legacy periodic cases continue to use their existing CFL
planner. The F6 case refuses adaptive time, final-time planning and mesh
or snapshot overrides that change the execution contract. Split at 64-step
boundaries by default and compare at 32 and 128 boundaries.
The replay caps stages at six slots and 128 steps per segment, 10,000
steps per run, 64 cells in 1D and 8×8 in 2D for this schema. A resource refusal
must distinguish stage, route, elapsed time and attempted precision.

| Case on the periodic unit domain | Mesh | Fixed dt | Frozen data | Times at 100 / 1,000 / 10,000 |
| --- | --- | --- | --- | --- |
| B1 smooth | 64 | 1/256 | u=1/2+sin(2πx)/512 | 25/64, 125/32, 625/16 |
| B1 forming shock | 64 | 1/512 | u=1/2+sin(2πx)/2 | 25/128, 125/64, 625/32 |
| E1 contact wave | 64 | 1/512 | γ=1.4, ρ=1+sin(2πx)/16, v=1/2, p=1 | 25/128, 125/64, 625/32 |
| E1 two-state shock tube | 64 | 1/512 | γ=1.4, v=0, (ρ,p)=(1,1) for x<1/2 and (1/8,1/10) elsewhere | 25/128, 125/64, 625/32 |
| B2 sine, potentially post-shock | 8×8 | 1/128 | u=3/4+sin(2π(x+2y))/512 | 25/32, 125/16, 625/8 |
| E2 contact wave | 8×8 | 1/128 | γ=1.4, ρ=1+sin(2π(x+2y))/16, v=(1/2,1/4), p=1 | 25/32, 125/16, 625/8 |

The amplitude choices retain resolvable nonconstant data and give a 1D
smooth Burgers pre-shock horizon beyond the longest fixed run. The forming
shock profile has inviscid characteristic crossing at `1/pi`, between
its first two observation times. For B2 the slope along the flux direction
gives initial characteristic crossing near 27.2, before the final target.
Use the observation as a test split,
not a PDE certificate. Verify at least one one-dimensional time halving at
fixed horizon and one horizon doubling at fixed dt. Keep positivity and CFL
conditions on all accepted prefixes. Capture a stress result for each requested
method even when the proof budget refuses the full horizon.

Use the MD64 fixed interval limits `2^-24` maximum width, `2^-26`
volume-weighted sum of absolute component discrepancies and `2^-22`
maximal component discrepancy, including slot zero. Unit-domain volume is
one. Preserve the existing HO64 thresholds for historical baselines. The
new thresholds inherit the cross-route MD64 comparison and are much smaller
than the nonconstant data variation. Record slack as the minimum budget
minus checked value for each metric, with separate physical margins
`rho-2^-24` and `pressure-2^-24` for Euler. Record available exact branch
identities separately. Use the existing stage CFL cap `1/2` and the stricter
scalar guard for the contraction path. Finite positivity margins prevent
singular Euler evaluations. Physical entropy retains its exact-real MD64
scope, independent from these discrepancy bounds.

Direct precision sequence is 160, 320, 640, 1280, 2560, 5120, 8192 for
first order and MUSCL. WENO uses 1024, 1536, 3072, 6144, 8192. The maxima
bound big-integer work while exploring long amplification histories;
starting precisions match the existing controls. Cap the whole solver and verifier budget per campaign case, including all
precision attempts, at 30 minutes wall time, 4 GiB RSS, one Lean worker and
256 MiB staged trace. For the two minimum cases use the 5120-bit rung as
the predeclared starting precision for B1 MUSCL and 320 bits for E1 first
order; higher available rungs are tried only if the classifier says
inconclusive. Each case stores its starting rung in the versioned
`segmented_certificate.initial_precision_bits` field. Reject values that
are not on the method's ladder with `invalid-initial-precision`.
The matrix evaluates the selected start precision against the frozen case. Lower rungs are measured in the separate sizing experiment.
Run 18 long campaign rows, each reporting its 100, 1,000 and 10,000 step
observations or the first cut-off. Split comparison and time-halving or
horizon-doubling controls are installed rows outside the campaign.
The long campaign has a ceiling of nine job-hours before smaller controls,
in up to six concurrent jobs. The nine installed positive and two
experimental rows each have the same 30-minute cap. Bound each of the
seven historical rows at 20 minutes and each of the 27 negative,
interruption or typed controls at five minutes. The shared build and install preparation
has a two-hour limit. These caps sum to 75,900 job-seconds, excluding queue
and artifact transfer time. Produce one shared build artifact for the
case jobs. No cap is relaxed based on the observed campaign results. For proposal
sizing, the [native Lean precision pilot](fixtures/f06/precision-pilot.lean)
uses the exact B1 initializer, shared float stages, current dyadic MUSCL
audit and every slot bound at 5120 bits. Its initial 32 steps took 18.51 s
and peak RSS was 81,548 KiB. The same compiled pilot completed 1,000
steps in 499.28 s with 81,192 KiB peak RSS and a largest weighted bound
of 3.361e-14. This pilot excludes capture serialization, persistent
checkpoint handling, native replay verification and the new two-sided
classifier. The compiled existing Euler line stage checker separately
completed the frozen E1 minimum observations at 320 bits in 84.68 s.
The existing Euler Cartesian checker completed 100 observations at 160
bits at time 25/32. Both Euler pilots use a legacy case projection whose
recorded dt words and exact terminal time agree with the F6 fixture. An independently proved integer-dyadic implementation
may replace expensive rational operations in F6 after equality of endpoints,
rounding and refusal classifications is checked. Report limit hits, elapsed solver/checker time per cell per stage,
maximum RSS, interval widths, precision attempts and first refusal. Use
separate capped jobs for campaign rows. Classify timeout/resource exhaustion,
numerical refusal, invalid input and inconclusive interval distinctly. The
historical baseline commands keep their reviewed settings.

Freeze each fixture, caps and thresholds with this proposal. Amend and
obtain a new FREEZE before changing any scientific or acceptance criterion.
Release minimum cases are B1 smooth MUSCL at 1,000 and E1 contact wave first
order at 100. Confirm state variation greater than `2^-12` in at least
one component at genesis and the terminal native state on each minimum
case. The floor is above the native error budgets and below the specified
initial amplitudes. Show a nonzero high-order transfer difference of at least `2^-30` in at least one absolute face transfer
component and stage on the minimum Burgers run. The comparator
checks that the real dispatch did not devolve wholesale to first order.

## Executable crosswalk and pins

| Existing layer | Proposed extension | Minimum missing proof or evidence |
| --- | --- | --- |
| `HighOrderBinary64.CheckedTrace.sound`, `CheckedTrace.final_cover` and `checkRun` | `certifyBurgersLineSegments_sound`, using precision-polymorphic `intervalStages`, `muscl_stages_related` and `weno_stages_related` | New precision-polymorphic wrapper around the current stage evaluator and guard/report logic. Prove agreement with old wrapper at 96 (MUSCL) and 1024 (WENO) bits under common gates, preserving old guards and bindings in `burgersLineLegacyStageBounds_agree`. For first order, relate all six slots of the shared forward and blend operators to the public first-order interval check. |
| MD64 `certifyTrajectory_sound` and per-route `certify*Step_sound` | `flattenSegments_sound`, `certifyBurgersCartesianSegments_sound`, `certifyEulerLineSegments_sound`, `certifyEulerCartesianSegments_sound` | Flattening, inherited final-state relation and sound word order. Add `eulerLineSegmentMargins_sound` and `eulerCartesianSegmentMargins_sound` using the saved-slot conclusion of the current one-step results. |
| Both native drivers and existing stage hooks | Versioned `segmented_certificate` case section, recorded native tableau evaluation and fixed-step continuation through the existing driver loop | Prove `FV1DDriver.evolveFixedFrom_append` over the ordered results of the shared fixed-step schedule: starting from a completed boundary's exact native state, index and clock, the next callbacks and final words agree with the corresponding uninterrupted suffix. Keep simulation and comparison separate. |
| E1W-B checked shadow and E1W-E Python experiment | `burgersLineShadowSegments_sound`, `classifyInterval_sound`, `promoteDyadic_preservesFits` and `changeBoxBasis_sound` | Scalar shadow radius transfer with guarded stage claims, checked retry and outward re-expression. Euler shadow/characteristic comparisons remain separately marked until proved with applicable domain and inverse conditions. |
| Qualified release v0.4.0 packer and test harness | Installable F6 native replay and case inputs, signed delivery kept separate | New exact digest, positive/negative package use outside checkout, and retained F5 evidence. |

The planned installed interfaces are
`fv1d --case CASE --f6-capture DIRECTORY [--f6-resume CHECKPOINT]`,
`fv2d --case CASE --f6-capture DIRECTORY [--f6-resume CHECKPOINT]`
and each driver with `--case CASE --f6-verify DIRECTORY`.
A bounded native replayer included in the package may implement the latter
with a stable path resolution. The case selects schema, segment size,
requested steps and the supported verification strategy. An optional `--f6-stop-after N` publishes a complete segment boundary and
exits with a partial-run status. It preserves the case identity and the final
requested step. The completed case and directory are sufficient for proof replay. No external checkout or
Python program is required by these installed commands.

Preserve accepted BLK/BLK-HO, C5, FP1–FP3, HO64, MD64 and M4 binding rows,
source pins, former flags and schemas, driver arithmetic and all operating
defaults. The stage hook reads existing values. A transport/API change
that could affect historical bindings must undergo the repository pin or
contract amendment process before implementation.

## Acceptance checks

Each result-map row names the route, comparator expectations, time, tolerances
and refusal. Produce stored positive and negative inputs, command and example
output with report schemas and migration notes. Check comparator challenges
and prove no added axioms. Compare native words stage by stage to an
uninterrupted execution and independently recompute exact time, chain,
selected per-stage numerical enclosure and both budget metrics. Mutations
cover reordering, truncation, missing stage, fabricated radius, foreign binary,
clock shift and wrong case/geometry. Include one intentional interval
inconclusive control and a separate resource refusal.

The matrix lists real frozen files under
`specifications/fixtures/f06`. Package the same bytes under
`share/cfdlean/f6` and validate every matrix command from the installation
root. The development harness generates only the declared negative mutations
and does not provide the native replay. Exit 0 marks a completed command
(capture remains unverified), 1 a proved numerical refusal, 2 invalid input
or binding, 3 inconclusive and 4 resource exhaustion.
The matrix holds one list of accepted exit codes per command. A campaign
capture may report completion or resource exhaustion. The separate verify
command supplies the mathematical status. A complete minimum
requires status `certified` from verification and every numerical gate in
its row. Experimental results expose their status and verified horizon.
CI checks the declared input and expected code and reason for every
negative row, including mutated inputs whose hashes are recomputed.
A retained original digest on altered bytes must produce `segment-digest`.
Refuse `1/10` in the exact fixed-dt field with `fixed-dt-not-exact`
and reject adaptive time with `adaptive-time-unsupported`. The
interruption control simulates an incomplete staging write and requires
the already committed checkpoint digest and resume path to remain valid.
Historical
rows run their actual programs as development controls.

Pass exact candidate CI, including bounded campaign jobs and installable
production build at candidate H. Execute the installation from outside the
checkout with the package-provided drivers, replay tool and fixtures.
Reproduce F5 regressions applicable to this release. Follow the cumulative
review and merge protocol before promotion. Measure runner queue delay,
solver/checker time and RSS after A and B, double step count and horizon
separately before extrapolation, and keep the release record separate from
the deferred private registered installation.
