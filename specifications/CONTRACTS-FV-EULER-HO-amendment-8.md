# F9 nominal MUSCL paired activity witnesses

Scope proposed for independent FREEZE. Candidate baseline
925d940c410d2d7dbddf84d5d880fc05b1b9db6a, develop base
98f84d28d085af39997b4497ff01f4873f573c86. The owner authorized
this amendment on 22 December 2026. Amend only the assignment of the
nominal high-order activity obligation under [amendment 7](CONTRACTS-FV-EULER-HO-amendment-7.md).
Every affected group requires both its original plateau replay and an
assigned companion activity replay. Keep the original result, case bytes
and obligation to check the original visits. The two inputs have
different identities and cannot share a receipt.

## Principles compliance

Apply [composition and coverage](../roadmap/PRINCIPLES.md#block-composition-and-conflicts),
[boundary separation](../roadmap/PRINCIPLES.md#6-physical-boundary-conditions-and-discrete-boundary-realizations-are-different-layers),
[composable certificates](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable),
and [run provenance](../roadmap/PRINCIPLES.md#14-a-formally-meaningful-run-needs-provenance).
Reuse the EulerHO driver, geometry, MUSCL reconstruction, boundary laws,
same-site high and low transfers, FE tableau, replay and independent
stage comparators. Extend the witness assignment and its consumer in the
verification layer. There is no change to the generic numerical layers,
binary dispatch, time update, theorem statements or precision limits.

## Block coverage

- Inventory: 925d940c410d2d7dbddf84d5d880fc05b1b9db6a, derive applicable limiters from CaseFile/Schema.lean and bounded FE dispatch from EulerHO Driver, PhysicalRun and Options. Cross-check nominal.cases, census.py, assignments.py, replay consumers and the independently enumerated paired fixture registry.
- Cases: bounded-uniform-stage, bounded-uniform-compact, bounded-graded-stage, bounded-graded-compact, outside-cohort
- Cover: bounded-uniform-stage | fv1d bounded uniform MUSCL reconstruction-budget blend with the ordinary stage replay | all six active limiters, four speed policies, four FE schedules and five boundary recipe families, two independent receipts with controls
- Cover: bounded-uniform-compact | same native uniform blocks and full compact expansion | same axes, bind original and companion independently to their compact traces and exact expanded visits
- Cover: bounded-graded-stage | fv1d truly graded MUSCL reconstruction-budget blend with ordinary stage replay | same axes, verify realized mesh and its slopes, both original and companion
- Cover: bounded-graded-compact | same native graded blocks and full compact expansion | same axes, independently verify geometry and both expanded visits
- Exclude: outside-cohort | cohort membership requires the registered inactive bounded MUSCL FE original with a nontrivial limiter and reconstruction-budget blend | other compatible configurations retain their existing witness assignment and gates

Each covered row has 480 groups. The boundary recipe families are
pressure, reflected, subsonic open, supersonic open and far-field. Both
branches of an open recipe must actually occur to receive their
respective keys. The ordinary route retains all branches in the
original assignment. Amendment 7 still assigns compact symmetry
credit to the pressure family. Other symmetry incidences remain
checked. Alias normalization and the membership of the six compact
batch families remain unchanged.

## Claims and hypotheses

Reuse [F9-REPLAY, F9-BLEND-RECON-FE, F9-BLEND-RECON-NATIVE
and F9-BLEND-RECON-CAMPAIGN](CONTRACTS-FV-EULER-HO-results.json).
This pair establishes dispatch, reproduction of the inactive transfer
on the registered original and the observed effective transfer on the
registered companion. It is not a new convergence or stability result.
Other requirements on conservation, admissibility, budget and
boundary accounting are checked under the same contracts on each
trajectory. A factor, raw sample difference or a solver success
message alone cannot establish activity.

Historical datum. Canonical nominal input bytes with the original
two-level density and center sampling. Require native capture, replay
and existing independent geometry, reconstruction, clock, boundary,
transfer and budget checks. Require the applied transfer words to
equal the attached low transfer words wherever the assignment claims
the inactive plateau, with the original physical branches present.
This can hold while a positive factor is reported. Preserve the
original absence of effective high-order activity as the negative
control and record the precise comparison. Keep refusals, incomplete
receipts and unexpected changes open. Do not reinterpret a refusal
as an inactive replay.

Companion datum. Keep identifiers, geometry, sampling, solver axes
and all case parameters except the registered density expressions.
At t=0 set rho = 1 + (x + x*x)/16. For exterior laws that read prescribed
density set rho = 1 + (y + y*y)/16 with y = x - u*t and u in {0, 1/4, 2}
from the original. Pressure is 1 and gamma is 3/2. For |ut| at most
1/512 on [0,1], density lies strictly between 511/512 and 9/8+1/512,
so the sound speed of this comparison field lies in (1, 5/4).
The sampled initial datum uses cell centers. The exact cell-average
correction h*h/192 is not applied. The reconstruction sees unequal
secant slopes (1 + x_left + x_right - 2*u*t)/16 on consecutive pairs.
This mathematics selects an input and does not predict the observed
branch or certify its machine transfer. Independently validate the
realized exterior data and branch at the performed stage, including
pressure-only subsonic outflow, and the original FE clock and CFL
configuration. Require the prescribed single FE visit at t=0, with
nonzero step and the frozen schedule rules. Any other visit count
or failed control remains open. Time-dependent behavior at t>0 keeps
its separate frozen campaign.

For the companion use the existing high_transfer_branches definition.
At an all-high or face-limited visit require available high transfer,
positive factor and at least one applied transfer whose words differ
from its own low transfer. Required realized boundary branches must
belong to that visit according to the existing branch predicate.
Keep the independent checks of the samples, low and applied transfers.
The companion supplies only this activity obligation. No numerical
threshold changes, including the 90 percent refinement activity
floor, the convergence floors and all sign and budget checks.
The 48 causal negatives and all refinement inputs retain their
original assignment.

## Executable crosswalk and pins

Reuse f9_nominal_campaign.cases for the historical bytes and
verify_case and replay_full_receipt for both roles. Factor the common
verification work when exposing the two role-specific acceptance
conditions. The installed fv1d invocation, inspected stages and
verified expanded compact payload remain the existing entrypoints.

The preregistered canonical registry has 1,920 distinct original
groups and 3,072 distinct declared keys. Its JSONL SHA-256 is
bd67ff54c036e3753183947819d8b316e4d0dade0ed22fd781f0b69f3a5093c4.
The original open-row evidence is pinned with SHA-256
b7d8c402939b5c5ce3abfc6f9f342f60eb942aff16d0d43ecd31e58d2cc3eaa9.
The generator prepare-nominal-muscl-companions.py from nominal.cases
has SHA-256
9122484a7b7b9f8189b8534898a1a5794b0e403061d94c3f5e9bd0028df1fea2.
Supply the private registry and input evidence to the reviewer.
The production inventory checker must also independently enumerate the
full applicable cohort from native and nominal assignments. It must
reject simultaneous omission from registry and receipts, and check
axes, original and companion digests, selector sets, canonical bytes
and exact declared differences. The observed outputs cannot define
cohort membership. Preserve all earlier archives with their
original provenance. A new candidate must earn its own receipt
where revision, executable, environment, case or contract differs.

Bind both role receipts to the same parent selector obligation,
the assigned role, recipe and case hashes, installed executable,
test-merge identity, tool and contract revision, trace and verified
expanded artifact according to the applicable report profile.
Record geometry, method, policy, realized branch and activity.
A case cannot supply the other role, or cover another key or
report profile. Join only independently checked roles. A partial
pair exposes its unresolved role and earns zero completed-group
credit.

## Acceptance checks

Check from isolated installation on the exact candidate. Mutations
cover omission of a key from both declaration and receipt, missing
or swapped roles, wrong profile or case digest, rehashed altered
external word, and a forged activity record with positive factor but
only low transfers. Compare original and companion with independent
data and stage checks. Preserve all ordinary, first-order,
producer, affine, temporal and experimental controls.

Before launching the full candidate, report per-family cap, completed
and open groups, samples and workload selection, capture, replay,
independent comparison, peak memory, artifact bytes, and observed
runner and job overhead where available. Cover nominal, producer,
affine, affine first order, controls, temporal and ordinary/spatial
campaigns. Use historical measurements with their exact identity and
mark unknown or extrapolated terms. Compare the projected workload
per slot against the existing six-hour shard window, reserved
finalization and cap. The exact proposed partition and incomplete
paths must be demonstrated on a bounded pilot. If a family does
not fit one pass, require a capacity plan using verified checkpoint
resume with bounded waves or a separately reviewed equivalent
partition before its full campaign. Never treat a deadline or
terminal refusal as scientific credit.

Retain the existing per-route command limits, resource caps and
verified checkpoint joins. Validate on a capped pilot the real
producer, upload-equivalent artifact, independent audit and
reconciliation after an interruption with at least one complete
checkpoint. For the paired cohort also interrupt between roles.
Replay the matching detached receipt or resume only the outstanding
work from the audited remainder. Keep terminal refusals separate.
Check exact resumed group and role sets, absence of repeated completed
work and unchanged coverage. Reject duplicate credit, changed
candidate identity or input, foreign child, stale remainder and
unaudited checkpoint. Byte-matched successful prior artifacts are
usable only with all original bindings verified. Existing old-head
artifacts retain their historical scope.

Require independent FREEZE at the exact proposal commit before any
companion execution and independent cumulative ACCEPT on the exact
implemented candidate. The reviewer reconstructs the compatible
cohort from source independently and checks both receipt consumers,
zero-credit failure cases and the per-family pilot plan.
