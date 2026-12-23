# F9 A17 · Paired MUSCL activity across grading producers

Request scientific FREEZE of the witness assignment and its acceptance
criteria. The proposal base is 7b337e67607807f8a5a3095d9082ca1697ff901a,
tree 1255010085b4b1dedcd4035b60b4f222190907d1, on develop base
98f84d28d085af39997b4497ff01f4873f573c86. The motivating evidence is
from cumulative candidate 7f2d5382fb7daa1a6556d7455899ed67546caacb,
run 51162051798, attempt 1. This amendment extends the paired witness
assignment of [A8](CONTRACTS-FV-EULER-HO-amendment-8.md) to alternate
producers of the same bounded line capabilities. A17 concerns the
verification layer. The accepted F9 calculations and A8 assignments
remain in force.

## Principles compliance

Apply [block composition and coverage](../roadmap/PRINCIPLES.md#block-composition-and-conflicts),
[boundary separation](../roadmap/PRINCIPLES.md#6-physical-boundary-conditions-and-discrete-boundary-realizations-are-different-layers),
[composable certificates](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable)
and [run provenance](../roadmap/PRINCIPLES.md#14-a-formally-meaningful-run-needs-provenance).
Use the installed `fv1d` decoder, existing mesh producers, MUSCL,
Rusanov, physical boundary laws, face transfer and scatter, FE
update, replay, and the shared A8 role checks. A17 makes the witness
role independent of the geometry producer. Keep the existing
partition for nominal A8 and extend the same assignment and receipt
join to every compatible alternate producer. Extend the capability
only in verification. No solver, theorem, arithmetic, precision,
scientific threshold or release interface changes are proposed.

## Block coverage

- Inventory: 7b337e67607807f8a5a3095d9082ca1697ff901a, intersect CaseFile/Schema.lean and `f9_compiled_amendment_routes.installed_rows` bounded Euler axes with `compact-batch/census.py` producer spellings, independently group via `assignments.recipe`, and bind both ordinary and compact profiles through `f9_affine_campaign.replay_full_receipt` and the A8 pair registry.
- Cases: widths-equal-ordinary, widths-equal-compact, geometric-one-ordinary, geometric-one-compact, map-identity-ordinary, map-identity-compact, geometric-graded-ordinary, geometric-graded-compact, map-graded-ordinary, map-graded-compact, incompatible-activity-contract
- Cover: widths-equal-ordinary | shared widths producer and ordinary pair checking | prove actual equal widths, keep original plateau control and require activity on the registered companion
- Cover: widths-equal-compact | same native producer and checked full expansion | bind both roles and reject foreign or reordered chunks
- Cover: geometric-one-ordinary | shared ratio-one producer and ordinary pair checking | exercise geometric normalization, both roles and the geometry check
- Cover: geometric-one-compact | same native ratio-one producer and checked full expansion | compare actual volumes and clocks in both expanded receipts
- Cover: map-identity-ordinary | shared identity-map producer and ordinary pair checking | check face coordinates, dispatch and both activity roles
- Cover: map-identity-compact | same native identity-map producer and checked full expansion | bind geometry and both role-specific expanded visits
- Cover: geometric-graded-ordinary | shared positive graded widths producer and ordinary pair checking | check actual nonuniform widths and both roles on that geometry
- Cover: geometric-graded-compact | same native graded widths producer and checked full expansion | reject mismatch with uniform and bind both weighted checks
- Cover: map-graded-ordinary | shared monotone graded map and ordinary pair checking | check actual nonuniform coordinates and both roles on that geometry
- Cover: map-graded-compact | same native graded map and checked full expansion | reject changed grading, preserve geometry and branch receipts for both roles
- Exclude: incompatible-activity-contract | A8 activity roles concern bounded physical Euler lines using limited MUSCL reconstruction-budget blending and one FE visit | reject out-of-cohort role claims and retain all other F9 witness assignments including periodic, affine, first-order, other integrators and spatial-only controls

Each route contains 480 recipes, 768 independently derived creditable
selectors and 864 role validation selector occurrences. Both counts
are required. The former counts the unique owners in the source
census. The latter counts the complete dispatch set on each recipe.
The joint axes are six active limiters, four speed policies, four FE
schedules and five boundary recipe families. Both profiles accept
these case files through their existing installed entry points. The
ordinary routes are explicit work in this amendment. Existing
compact producer obligations alone are insufficient to establish
ordinary replay. The implicit uniform and canonical width-list
baseline cases retain A8. The 120 greedy supersonic native recipes
are included. The already observed failures of the A8 positive role
remain open. Their outcome cannot remove any recipe from this cohort.

## Claims and hypotheses

Reuse F9-REPLAY, F9-BLEND-RECON-FE, F9-BLEND-RECON-NATIVE and
F9-BLEND-RECON-CAMPAIGN from the
[F9 result map](CONTRACTS-FV-EULER-HO-results.json). Keep claims
at the level of the existing replay profile and actual installed
trajectory. For the original, verify the realized geometry, branches,
clock, samples, budget and replay, and verify that the applied
transfer words equal the corresponding low transfer words. Preserve
the existing outcome and immutable archive for each original. A
historical missing-activity record may contain a verified native
trace, while its receipt remains open on its historical contract.
Re-evaluate that trace as an original-role witness only through a
verified binding to the same executable, data, environment, checked
geometry and applicable contract. Otherwise earn a new receipt on
its required candidate. The original does not supply companion credit.

For the companion apply the A8 density expression to the case after
constructing the selected producer. Preserve the grading declaration,
Euler gas, pressure, velocity, sampling, boundary policies, flux,
reconstruction, limiter, integrator and time inputs. Change only the
initial density to `1 + (x + x*x)/16` and the existing prescribed
exterior density expressions to `1 + (y + y*y)/16`, with `y = x - u*t`
and `u` the unchanged A8 transport speed. The A8 one-visit and
`abs(u*dt) <= 1/512` conditions remain. For any strictly ordered
realized centers the exact consecutive secant slopes are
`(1 + x_left + x_right - 2*u*t)/16`. This supports the preregistered
input independently of uniform spacing. It does not imply activation
or an accepted entropy budget in binary64.

Retain the original exact-field check for A8 and for the exact
producer companions `widths-equal`, `geometric-one`, `map-identity`
and `map-graded`. The original plateau stays exact on every
producer. For the `geometric-graded` companion, independently derive
the realized binary64 center words from the producer and bounded
line geometry. Round the geometric cumulative sums and quotients
in the existing `CaseFile.resolveMesh` order, decode the width
words and normalize their exact rational prefix sums on the physical
line. Round the exact physical midpoints with the `physicalFloat`
round-to-nearest-even rule. The checked trace must agree with those
center words. This also distinguishes a correctly rounded field
sample on a wrong geometry from an acceptable sample.

At each bound center word x, compute the expected density with
`RN(1 + RN(RN(x + RN(x*x))/16))`, where RN rounds an exact rational
operation to binary64, ties to even. For prescribed exterior density
first form `y = RN(x - RN(u*t))` from the exact patch-site and stage
time words and use the same staged polynomial. A8's only accepted
visit remains at t=0. Verify pressure and velocity from their
prescribed values and every conserved word of the initial state.
In the order of `BoundaryPrimitive.conserved`, form `mx = RN(rho*vx)`,
`my = RN(rho*vy)` and
`E = RN(RN(p/RN(gamma-1)) + RN(RN(RN(mx*vx) + RN(my*vy))/2))`.
Every checked word must match exactly. No tolerance is introduced
and no arithmetic path is substituted. Reject a one-bit mutation of
a correct rounded center, density or conserved word and a rehashed
exterior sample mutation. The exact A8 check is retained where the
expression is exactly representable. Independent rational rounding
and the full-word comparison bind the same declared datum on the
non-dyadic geometry with equal discrimination against altered words.
The static oracle SHA-256 is
`29eb768672eeb23fc23c7aca27167d6b86adcc2f4204ce6778f66411b31e160a`.
It matches archived center words for all five producers and shows
rounding at all eight `geometric-graded` centers for the companion.
This concerns all 960 recipe–profile pairs for that producer, 192
per boundary family. No companion was executed to obtain these words.

Require the existing A8 `high_transfer_branches` activity predicate after the independent
validation of the new trace, with all specified branches on the
same accepted visit. On that visit, the effective transfer predicate
requires a changed applied transfer somewhere at the required
positive factor and available endpoint, and the A8 branch predicate
identifies the available positive-factor boundary branches. Preserve
that predicate and do not infer a change on every boundary transfer.
A failing native input, rejected budget,
missing incidence, unavailable high transfer or missing bound leaves
the corresponding role open. Keep the F9 90 percent refinement
activity floor, all measured order floors and negative campaigns.

Equal widths from different producers do not imply exact runtime
equivalence. The current geometric tolerance is not a proof of
word identity. No credit is transferred across producers or profiles
by this proposal. A later equivalence proof would have to bind the
geometry words used by the numerical path, inputs, execution order,
arithmetic and report mapping, and independently exercise the
producer dispatch with negative controls.

## Executable crosswalk and pins

Generalize the existing role partition and join before sharding,
using producer identity as part of the parent obligation. Reuse
`f9_batch_cases.resolve_case`, the grading adapter,
`f9_muscl_activity.companion` and `check_activity`,
`f9_nominal_campaign.verify_case`, and the ordinary and compact
replay paths. Preserve the original bytes and independently verify
which producer is exercised, which geometry is realized and which
boundary and transfer visits actually occurred. `producer` candidates
must not classify membership from observed failures or a fixture
lookup alone. Derive the membership independently from dispatch
and reject simultaneous omission from declaration and receipts.
Both roles bind the producer, recipe, case bytes, profile, exact
candidate, executable, trace, checked scope and role before any join.
Use the existing compact checkpoint and independently verified retry
mechanism for both profiles. No substitution by another producer or
another policy is allowed.

Resolve the bounded nominal case once with `cases` and retain its
returned branch set. Apply the bound producer with the existing
`grading` adapter before checking the original digest or deriving the
companion. Extend `resolve_case` at this shared point. A `decode_case`
call without applying the producer tail cannot supply this role. Pass
the producer label itself to the shared activity geometry check and
check the exact grading declaration and realized faces, centers and
volumes with `check_grading`. Maintain A8’s mapping for its nominal
`uniform` and `widths-graded` inputs. Never infer `widths-graded` from
the generic case kind `widths`.

Verify each role against the complete branch set returned by `cases`.
The reflected-wall pair must exercise both reflected wall and
symmetry. The pressure-wall pair must exercise pressure wall and
symmetry. Publication projects these validated roles onto the distinct
source-census credit owners. The reflected-wall pair has no symmetry
credit to publish, while its symmetry role obligation remains required.
There are 960 added symmetry validation occurrences across both
profiles. An adjustment to the owned selector set cannot remove
these obligations. The preregistrar independently calls `cases` to
obtain the complete branch set and checks the owned set is contained
in it. The recipient reconstructs both sets before joining the roles.

Name the new canonical `producer-muscl` registry and pin it separately
from A8 `REGISTRY_SHA256`. It carries producer identity, profile,
`credited_selectors` from the census,
`role_validation_selectors` from `cases`, and both case digests. It
must reproduce the pinned `fa8258d4…` registry byte for byte from
the source inventory. The
`producer-muscl` and `producer-muscl-stage` logical families share
the existing producer jobs and use the respective compact and
ordinary replay checks. Place the split and role identities before
sharding. Remove the plain single-role assignment where a pair owns
the existing compact offer. Include the ordinary role family in the
source-derived compatibility and completion checks.

For a terminal refusal on either the original or the companion
before activity comparison, the producer records the preserved
driver status, reason, exit and location. Bind the assigned role and
the original, companion and executable identities. Use the existing terminal refusal record and
A15 diagnostics, where available under the applicable diagnostic
contract. Absence of a typed sidecar does not change the preserved
process refusal. The independent checkpoint recipient verifies the
terminal role binding and leaves that parent open. The ordinary and
compact producers must not retry a terminal refusal as a missing
checkpoint or join it as a positive role. This applies to greedy
supersonic and any other native refusal. The common cause of the
supersonic companion failures remains a separate investigation.

The private source inventory contains 2,400 distinct native recipes,
4,800 recipe–profile pairs, 7,680 selector–profile credit bindings and
8,640 validation selector occurrences. The first hash below pins the
credit census and the second pins both selector sets.
The source-cohort JSONL SHA-256 is
`d48b6da89992b41ffd516df5d524d1e00975490c680d7b096300cda6ac6bf059`.
The canonical preregistered original and companion digest pairs have
SHA-256 `fa8258d40cd9a41ad83b4578cdb10dde142ad73cd914139295bddb90b185f51f`.
The registrar generates the historical case through the existing
producer resolver, applies the existing A8 companion transform,
then reverses the allowed density fields and demands byte equality
with the original. It reads no new numerical output.

The bounded pilot has 20 pairs, two per producer and profile. Pick the
lexicographically least SHA-256 of the canonical compact recipe in
each of two strata, greedy supersonic and its complement. Resolve
identities by the ordered selector list for equal hashes. The pinned
selection SHA-256 is
`38548c8fac971d54f613fa3537fd934a6408b8071bab7f6f5800d540307e4035`.
Freeze exact identity and selection with the reviewer. No alternate
inputs are selected in response to a failure. The pilot measures and
can expose open obligations; it is not acceptance of the full cohort.

## Acceptance checks

Use existing Lean and native proofs, with installed case and replay
checks on the exact candidate. Check both receipt consumers against
omitted source axes, omitted profile, invented producer, swapped or
missing roles, wrong input or mesh, a `widths-equal` case claimed as `widths-graded`,
foreign binary, copied receipt, rehashed changed exterior sample,
removal of reflected-wall symmetry from the role validation set,
double publication of symmetry credit, incorrect compact order, and
positive-factor verdicts with unchanged transfers. Execute the
unchanged-transfer mutation in both ordinary and compact recipients
and for nominal A8 and alternate producer routes. Check the original negative condition on the
actual data. Check both profiles at the normal entry point from an
isolated install. Existing convergence and discontinuity checks
remain required and independent.

The bound before verified reuse is 9,600 roles for 4,800 pairs.
Against the old 2,400 compact single-role recipes, the worst case
adds 7,200 role executions. The 1,192 observed inactive originals
are archival inputs, not an estimate of all failed roles. Before
launching a complete run, measure the pilot capture, replay, audit,
artifact volume, memory, wall time and runner-minutes by producer
and profile. Keep the existing per-case limits, six-hour shard window
and 7,500-second checkpoint reservation. If the measured plan does
not fit, use audited resume without completed or terminal group
re-execution, or obtain approval for a separately reviewed equivalent
partition. Interrupt the pilot between roles and verify that a checked
original is skipped, a terminal refusal is preserved, and only the
audited remainder can start. Do not waive terminal failures to achieve
a green aggregate.

Require independent FREEZE on the exact proposal head before any
new witness execution or coverage implementation, independent
reconstruction of the full inventory, and independent cumulative
ACCEPT with green CI on the exact F9 integration candidate.
