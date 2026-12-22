# F9 nominal dispatch witnesses for individually proved refusals

Request an independent FREEZE of the exact registry and the two-role
acceptance rule. The owner authorized this assignment change on
22 December 2026 after the independent feasibility verdict
f467311c-d259-4078-ba4f-812b85c21dd7. The local baseline is
9bf35b3d87fe0404f82f51aea4ba9eb80df39b2c, tree
399983e74fac9598e0a66e2f6e278c6df5cd3eeb, over develop
98f84d28d085af39997b4497ff01f4873f573c86. Amend only the nominal
assignment described below under [amendment 7](CONTRACTS-FV-EULER-HO-amendment-7.md).
The [paired MUSCL activity assignment](CONTRACTS-FV-EULER-HO-amendment-8.md),
all other witness assignments and every numerical requirement remain
in force.

## Principles compliance

Apply [composition and coverage](../roadmap/PRINCIPLES.md#coverage-before-freeze),
[boundary separation](../roadmap/PRINCIPLES.md#6-physical-boundary-conditions-and-discrete-boundary-realizations-are-different-layers),
[composable certificates](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable)
and [provenance](../roadmap/PRINCIPLES.md#14-a-formally-meaningful-run-needs-provenance).
Reuse the EulerHO driver, boundary laws, mesh, numerical blocks, run
profiles, capture, replay, comparators and published theorem
statements. The witness assignment, receipt join and nominal
verification adapters are the only implementation scope. The same
registry consumer must work for all evidence profiles in this
amendment. Do not fork a numerical implementation or dispatch on the
physical cause of a refusal in a solver or replay block.

## Block coverage

- Inventory: 9bf35b3d87fe0404f82f51aea4ba9eb80df39b2c, enumerate f9_compiled_amendment_routes.installed_rows, match f9_amendment_inventory.campaign_keys and f9_nominal_campaign.cases by exact selector, data and profile, and match the compact owners through compact-batch/census.py, assignments.py and f9_batch_plan.nominal_partition. Join archived nominal rows and independently proved individual diagnoses by shard, ordinal, selector set and original case digest.
- Cases: line-far-field, line-supersonic, plane-far-field, plane-open, unchanged-assignments
- Cover: line-far-field | bounded fv1d geometry, graded and uniform, same far-field laws, F7 policy, MUSCL or WENO and native EulerHO tableau | pinned original refusal, independently diagnosed arithmetic, native positive trace and replay for the exact affected profile
- Cover: line-supersonic | graded fv1d MUSCL original flux blending, greedy, both open regimes and all three frozen tableaux | pinned original positive finite-step defect, independent data and branch checks, native replay and unchanged budget on positive trace
- Cover: plane-far-field | indexed rectangular or sheared fv2d geometry, original F8 far-field, same endpoints policy, and existing MUSCL or WENO correction paths | pinned original positive pair residual, native complete report and dispatch, geometry and independent replay in the assigned profile
- Cover: plane-open | indexed fv2d geometry, prescribed original open laws and symmetry, EulerHO MUSCL or WENO with original endpoints or legacy policy | pinned original positive pair residual, all obligated boundary branches on native positive trace, exact reported policy and replay
- Cover: unchanged-assignments | all other compatible nominal, first-order, affine, producer, temporal, control and spatial obligations | current census plus exact original requirements, no change to dispatch, review, evidence or assignments unless explicitly registered and individually justified

Inventory membership requires an original mandatory nominal group and
individual, signed diagnostic evidence. The open historical archive
is incomplete. Recurring status codes, matching requested selectors
apart from profile, and a shared geometry or tableau cannot establish
a mechanism on another datum. Timing, parsing, geometric, comparison
or other implementation errors remain normal defects. An inconclusive
interval remains unresolved. There is no inferred credit or bulk
application to the 1,741 records originally unclassified. A new
diagnosis can be considered under the owner's authority only after
its per-case proof and through a separately frozen registry revision
before any new execution. This proposal freezes one finite cohort.

## Claims and hypotheses

Reuse [the F9 results and replay map](CONTRACTS-FV-EULER-HO-results.json).
A pair has one nominal selector-group assignment, and two disjoint
roles. The original shows the selected executable refuses a datum for
which the cited signed mechanism was independently demonstrated. The
positive record shows the required configured blocks dispatch and
the usual run certificate applies on its own input. It conveys no
certificate for the original data. Distinguish the role receipt from
the claim about the original arithmetic. The refusal tuple includes
status, exit code, reason, step, FE label and incidence or cell when
present. Require the candidate negative control to match the
registered tuple and reason with guarantee false. A timeout, absent
file, wrong policy, ambiguous interval or different reason gives no
credit. The refusal must also produce no valid verified trajectory
artifact for this assignment.

The latest exact diagnostic covered five last-update rounding
failures, three repetitions of a finite-step failure at the direct
inflow and nine pairs failing with the stored speed coefficient. An
ideal or next-up speed gives a different result on the latter
arithmetic comparison. It cannot change the run, speed policy or
required negative result. A repeated FE algebra argument is shared
only after proving equality of its decoded operands, budget and
signed update; a pair argument may also normalize a common positive
area/coefficient scaling or reverse orientation and swap states.
Neither argument merges case identities, replay, report profiles
or declared keys.

Positive line far-field data use rho = 1 + (x + x² + x⁴)/32 at the
existing sample points, pressure 1 and the original velocity 1/4.
Prescribed far-field density uses the same polynomial at x - t/4.
The derivative is strictly positive on the sampled line; curvature
gives unequal secants, and a quartic term avoids globally quadratic
data on the WENO substencils. This input targets a finite nontrivial
reconstruction after the former nearly inactive weak update, without
a margin chosen from measured output. The same recipe is used for
the originally sinusoidal EPO rows because the target is distinct
sample data rather than inherited equality.

Positive graded supersonic line data use rho = 1 for x less than
11/16 and 1 + (x - 11/16)/4 thereafter. Inflow stays (1, 2, 1)
in density, velocity, pressure. The threshold is the face before
the last two cells in the original widths. Those cells have distinct
states, and the first six begin at the inflow datum. This reduces
the direct-inflow discrepancy for the short frozen schedule without
removing the open branches or the interior variation. Stage checks
must establish any actual preservation and the sign. Initial
agreement alone gives no finite-step guarantee.

Positive indexed open data preserve the mesh, provider, original
velocity (1/4 or 2, 0), pressure and symmetry laws. For transverse
row j, let y_j = (2j + 1)/16 and rho = 1 + (y_j + y_j² + y_j⁴)/16.
The west exterior uses these values on the original eight transverse
row strips. This varies the states in the direction of the failed
pair and leaves the direct-inflow datum matched to the sampled row
at initialization. Quartic variation supplies higher divided
differences with the original geometry. A separate exact expression
check derives exterior data at every visited point and time.

Positive indexed far-field data instead use rho =
1 + (x + y)/16 + (x⁴ + y⁴)/32 at existing affine cell centers.
The exterior uses the translation x - t/4 in this expression.
This distinguishes both axes, including sheared geometry, and
preserves the original constant pressure and velocity. All indexed
initial words use the existing conserved-variable builder with
exact rational primitive inputs and binary64 word encoding. Stage
checks reconstruct those words and the actual prescribed fields
independently.

The models preserve the original gamma, data sampler, mesh,
provider, reconstruction, limiter, correction, time configuration
and evidence profile. They preserve the original set of mandatory
realized boundary branches. Validate actual regimes, realized
selectors and the clock even if the configured boundary names match.
The prospective perturbations give no assurance that any positive
native run will pass. Freeze one input per group and treat a failed
pilot as open. Do not tune, retry with different data, change the
coefficient or switch to wave-bound for a requested endpoints key.
Require every ordinary diagnostic, activity control, sign,
conservation, positivity and boundary budget applicable under the
original contract. The 90 percent refinement activity and order
thresholds and the 48 historical causal negatives are unchanged.

## Executable crosswalk and pins

The positive role uses f9_nominal_campaign.verify_case with the
original expected selector obligations and the matching complete
stage or expanded compact replay. Reuse its native installed command
and independent arithmetic checks, including standard negative
fixtures and effective transfers where the original policy demands
them. No episode of fallback satisfies an effective high-order
obligation. Verify the input-to-expression crosswalk in a separate
comparator. The negative role invokes the same executable at the
same profile with the original canonical bytes. Store the exit code
and native status independently of the role result. Compare original
case digest, native status and the signed diagnostic evidence.
Where the negative path exposes no native Phi or updated-state
trace, distinguish offline diagnosis from the native refusal tuple.

Reuse the paired witness assignment and checkpoint lifecycle. Factor
identity and join checks with the existing paired activity
implementation. Keep role semantics explicit. The two registered
compact profiles are currently selected by both the ordinary
blend-reconstruction inventory and the compact nominal inventory.
Both consumers derive the same selector group, recipe bytes and
native profiles. Their one complete pair is assigned to the compact
checkpoint producer. Its independent audit must supply the union of
controls needed by both existing consumers. The ordinary aggregator
consumes the exact audited compact pair for its overlapping keys,
and the batch reconciler consumes the same verified role identities.
Reject overlap between direct execution and audited redirection,
omission from either consumer, or any mismatch in ordinary controls.
Only the two registered duplicate assignments are redirected.

The 18 stage pairs use paired manifests in the existing nominal
checkpoint jobs. Preserve the 4 GiB stage-producer cap independently
of compact limits. Keep the existing ordinary aggregation and validate
its exact redirection to the audited stage pair, with all controls
preserved. The two profile manifests stay separate and share the
existing job deadline without altering admission or retry guards.
Schedule these small manifests before the plain nominal workload.
No new job family is needed. Derive and verify the removal of the
redirected cases from their original execution streams and preserve
the exact same obligations in their original coverage aggregators.
Preserve all owners of distinct provider, geometry and affine runs.
In particular, preserve the geometric-graded and map-graded producer
rows that share the two compact selector suffixes. Their provider
recipes differ and neither consumer may use the nominal role receipt. Both independently verified roles must match case, profile,
selector group, executable, candidate tree, environment, assignment
and audit identity before credit is granted. One passing role leaves
the other role explicitly open. Keep the two case digests distinct.
Regenerate the registry from original inputs, not from observed
results. Pin the positive case bytes and the original refusal tuple
before any positive invocation.

The cohort contains 20 groups and 33 declared selector keys. Two
groups have identical compact case bytes and selectors in both
current nominal execution inventories. Eighteen groups are stage
cases in the ordinary inventory. The amended plan assigns each of
the 20 groups to exactly one producer. It contains the 17 feasibility cases and the three individually
proved historical shard 25 cases 89, 2073 and 29849. Cases 89 and 2073
have the signed last-update comparison, while 29849 has a strictly
positive pair at the stored endpoints coefficient. The offline checks
confirm that 2073 shares the entire weak arithmetic expression with
sample 01 and that 29849 shares the pair expression with sample 13
after common positive scaling. Case 89 shares the update operands with
sample 00, but the ceiling differs and each residual was checked
separately. The 1,738 other archived rows remain open.

The private preregistered JSONL holds all original digests, expected
negative statuses, selector groups and canonical positive cases.
Its SHA-256 is fed9764d55fd4e0e92e0a388f0454e057b5b9dceb5d357a0393fedd0cfac6802.
The generator prepare-refusal-amendment.py has SHA-256
a176f12ee6041981094412179374a7c75a22624a1c23029199e0be1d3ed64c7a.
The index of the 1,741 prior residual rows has SHA-256
34b68e4dcc0a27513bef1def6b421966a4627247fab790be26ea602828be1ff6.
The post-generation inventory verifier, which queries both current
owners from source, has SHA-256
64d6cf194d1a99e6a9c12403ba8df3cebadb94c3440d69ef04030763ebe9fab2.
The registry pins each original process exit code separately from
the native JSON tuple. Each historical archive confirms code 2.
The auditor checks both, including the actual exit code independently
of any producer role classification.

The diagnostic manifest AMENDMENT-9-DIAGNOSTIC-SHA256SUMS has SHA-256
2da2f74994281cd0773512641e773a69c393f1c5b1b77cac50464e831ab11efe.
It pins the archived shard 25 native bundle, original case bytes,
reproduction records, signed arithmetic inputs, checker, outputs and
cross-case identity checks, and links the separate manifest for the
17 later cases. Use both manifests to reconstruct the cohort before
running any witness. No positive input in the registry was run
before this proposal.

## Acceptance checks

From the exact isolated candidate, run the prescribed positive
cases only after FREEZE. Use the existing six-hour shard window,
7,500-second guards, command caps and memory limits. Stage and
compact role producers and consumers must reject omitted membership
in both declaration and receipt, duplicate assignments, changed or
swapped roles or profiles, a mismatch between expected and observed
refusal, missing native status, wrong case or binary, altered
external words, and a forged verified receipt. Exercise actual
interruption and audit of a partial pair. Resume only the open
role and reject a foreign or unaudited checkpoint.

Before the full campaign report per-family costs, the residual
groups, complete and interrupted coverage and comparison with
frozen capacity. Bind new group evidence to the exact candidate and
keep the current limits. This amendment cannot authorize lowering
either guard, accepting incomplete archives or reusing an artifact
whose tree, executable, data, environment or contract differs.

The independent reviewer must derive the affected nominal paths
from native dispatch and both owner inventories, check the exact
registry and diagnosis for every group, and verify that the input
formulas preserve the numerical contract and required branches.
The final candidate needs all ordinary F9 evidence, green exact
CI and cumulative ACCEPT. A feasibility verdict grants neither
FREEZE nor ACCEPT.

## Registered single-case revision after the frozen pilot

Request a new FREEZE only for the positive case of group 37394 and
its exact registry revision. This one exception applies to the
37394 positive role under the owner's 22 December 2026 authorization
to revise witness assignments for individually proved refusals,
subject to a fresh independent FREEZE. The frozen one-input rule
continues to apply to every other group. If this replacement
refuses, that failure is final under amendment 9 and any further
input requires a separate amendment.

The initial frozen H was
c5cdccff94588a9963d6f45dd2b065563222e48a. Preserve that registry and
pilot outcome. On its isolated baseline, all 20 negatives matched
and 19 positives completed, replayed and passed the independent
stage and exterior-data checks. The remaining positive refused at
step 0, FE label 3, incidence 56, with positive-entropy-defect.
The probe on the exact frozen failed case reproduces the same
status. At the normalized face, only normal momentum differs
between the two decoded states and the lower bound on Phi is
strictly positive, about 5.7437054e-90. This is a demonstrated
remaining failure of the original proposed positive input. Its
case digest is
d4e9daa7515cf52ce283548c166d8823bf9ee4e07de9cdcfa2bc7902a50cb372.
Retain that attempted input and its failure as additional evidence.
It cannot supply either of the assigned roles.

The positive revision uses in each row j of the same rectangular
mesh rho = 1 + q_j/64, where q = (0, 8, 2, 5, 10, 3, 9, 1).
Keep pressure 1, velocity (2, 0), and prescribe the same row
density in the west open patch at initialization. The positive
input changes only the initial conserved words and the west
prescribed density. The row pattern gives isolated extrema and
one monotone stencil rather than making both reconstructions
follow the same smooth transverse profile. In a piecewise-linear
uniform MC stencil with constant reflected density at both ends,
the interior row with data (2, 5, 10) has slope
min(6, 4, 10) = 4 in these units. All other slopes vanish.
The magnitudes of the differences between adjacent traces in
row order are (8, 6, 1, 3, 7, 6, 8) divided by 64 at
initialization. This scalar model motivates a nontrivial separated
pair before machine reconstruction. It does not assert equality
to the native stencils or preservation through later stages.
The proposed positive run must exhibit a nonzero reconstructed
slope as well as pass every existing stage, branch, clock,
entropic, positivity and replay control. Use the existing
effective-slope diagnostic. If it refuses, retain the refusal
and leave the group open for scientific assessment.

The revised complete registry has SHA-256
72a93e98c76ddc6889a8dfe69586273dbaeeae780ad7dc407611d25fbcd50c72.
Only the positive datum and its recipe and digest change for 37394.
The revised case has SHA-256
d97b5d427d99da67e12b2fabc1ca67f943dc4a0db2f479294c5965af60b321f3.
The preregistration generator prepare-amendment-9-single-revision.py
has SHA-256
382dc1572447af97ef309be9fdba2974231869a867f97fe950d791057047fbd2.
The pilot summary and its failed-face sign check have SHA-256
7e42843ee325d9bf6c4deba62a07546ae22c8555bc805f40d9d3a468bc71f4c6
and 1e04d306845cc66d459eddee30e569ac7f73a9f6b3b35ea80850ef96b8f9243a.
The partial archive open.json retains the frozen amendment-8
digest b7d8c402939b5c5ce3abfc6f9f342f60eb942aff16d0d43ecd31e58d2cc3eaa9.

In the local pilot on the same installed binary, the unchanged
39 roles keep their documented status and are not executed again.
A local check of the revised input, after FREEZE, may reference
them by their original evidence identities. It cannot grant their
credit to a future cumulative candidate with different provenance.

For the local revision only, run-refusal-amendment-single-revision.py
and its shared pilot helper run_refusal_amendment_pilot.py have SHA-256
67b7a9662243188260e319925750c3a92badfe0b5fe18569f55e0c7faf22dafc
and c1d346931e2ca7b99ab19e936e048be623b4c611279b517e7b6dc273fbb0e3e5.
Supply the new review JSON and process exit record as explicit
arguments. These bind the exact FREEZE, the pinned prior local receipt identities and
the existing effective-slope condition. Enforce that condition
in both the production producer and the recipient audit.
