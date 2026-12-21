# F9 compact replay batch for the existing expanded visit audit

The weak low-endpoint amendment requires the independent audit on
every forward visit of the frozen temporal cases, including all
32 and 64 SSPRK3 steps on the installed 8 by 8 meshes. The existing
single-step expansion repeats complete compact verification for
each requested index. In the archived WENO temporal run, the
32-step replay took about 437 seconds and the 64-step replay
about 693 seconds, before the cost of writing an expansion.
The latter exceeds the 600-second single-expansion budget on this
runner. Sequentially repeating those runs 32 and 64 times would
take about 16 hours, before the independent comparisons and the
other jobs. The F9 science job has a six-hour limit. These are
measurements from the historical isolated candidate, with binary,
cases and exact log digests retained. The final candidate requires
its own measurements.

## Principles compliance

Expose a batch export through the same replay and stage-record
blocks shared by fv1d and fv2d. Preserve the existing case
selectors, compact format, ordinary and spatial report shapes,
arithmetic schedule, numerical operations and the single-step
expansion invocation and caps. The batch is read-only evidence
export for an existing compact run. It performs one full native
verification, returning the ordinary records from that same replay.
Keep the independent numerical comparison in the installed
acceptance campaign.

## Block coverage

- Inventory: the compiled EulerHO Driver, PhysicalRun, PeriodicRun, Options and FVMain/FV2Main dispatch on the exact candidate source. Reconstruct the applicable profiles and provider families from these bindings and require the native compact combination census.
- Cases: compact-batch-line, compact-batch-plane, compact-batch-bounded, compact-batch-physical, compact-batch-copy-owner, compact-batch-polygon, compact-batch-refusal
- Cover: compact-batch-line | fv1d periodic implicit uniform, explicit equal and genuinely graded compact profiles | width-list, geometric and map producers, first order, WENO and MUSCL including the geometric Barth–Jespersen path, full replay and legacy single-step parity
- Cover: compact-batch-plane | fv2d periodic Cartesian and sheared tensor compact profiles | first order, all directional and geometric MUSCL variants and WENO, verify each actual reconstruction and ordered transfer
- Cover: compact-batch-bounded | fv1d bounded uniform and graded physical-v2 compact profiles | all bounded reconstructions and both prescribed and state-based boundary categories
- Cover: compact-batch-physical | fv2d indexed rectangular, sheared and admitted affine physical-v2 compact profiles | all applicable reconstructions and realized wall, symmetry, open and far-field cases, including exact 32 and 64 step time-dependent far-field FE visits
- Cover: compact-batch-copy-owner | fv2d indexed rectangular, sheared and admitted affine tensor copy-owner profiles | branch provenance, approved first and high order and affine variant controls
- Cover: compact-batch-polygon | fv2d first order admitted triangular, nonaffine and mixed polygons with physical-v2 or copy-owner | verified ordinary steps with checked volumes and patch incidence, reject high-order request requiring F12
- Cover: compact-batch-refusal | both executable entrypoints and the independent recipient | reject ordinary and spatial requests, wrong case and executable, altered native trace, shifted or duplicated index, missing visit, incorrect step hash, incomplete export and cap exhaustion

The compiled providers above use Euler/Rusanov with the four established
speed choices and all three tableaux and four schedules. First order
takes no correction. MUSCL selects all seven frozen limiters. WENO uses
its positive epsilon or default. The reconstructed paths exercise no
correction, check with both public spellings, EPO, blend and
blend-reconstruction. Require 78,048 normalized compact selector keys
under the accepted geometry and boundary grouping, including 1,296
checked first-order polygon keys. Derive and compare this count and
the members of each group against the native source, the existing
ordinary/compact/affine inventory and actual installed batch receipts.
Group keys only where existing proof and dispatch establish identical
record and replay consumers. Include all applicable producer and
affine-variant distinctions, all realized wall and open branches,
all limiter and speed combinations, both word-specific SSP ledgers,
CFL shortening and a genuine zero-step compact run under an admitted
CFL fixed-count policy. Its verified batch has zero entries. The
positive prescribed-dt step constraint and positive declared time
remaining in adaptive mode stay enforced. Reject unrelated schemes,
incompatible case fields, invalid geometry and insufficient stencils
through the existing guards.

### Joint installed witness map

Run census.py from this bundle with the exact source's
.github/scripts on PYTHONPATH. Verify the counts and per-family
digests in census.tsv. Each digest covers sorted UTF-8 selector
keys with one LF per key. A simultaneous omission from the plan
and the emitted receipts must still fail this generation from
native and independent provider bindings. The compact axis-only
summary is supplementary. It cannot satisfy a batch key.

| Family | Keys | Native witness and execution plan |
| --- | ---: | --- |
| nominal | 78,048 | Extend f9_nominal_campaign.cases for accepted reconstructed compact modes and check_f9_periodic_first_order for compact first-order and polygon modes. The full request tuple and the realized selector from the verified full visits must match. Use 32 nominal shards over the sorted case groups. |
| affine | 345,600 | Reuse f9_affine_campaign.build and its canonical companion. Require verified batch receipts for every variant identity and normalized compact key. Preserve the existing eight shards per affine variant. |
| affine-first-order | 8,640 | Derive the first-order variant counterpart from each indexed producer and variant. Use the same mapped mesh and case adapter. Record when the legacy ordered quadrilateral predicate hands off to the checked polygon route, independently verifying the geometry and all first-order clocks and transfers. Include these rows in each corresponding affine shard. |
| producer | 86,592 | Repeat producer choices at each applicable periodic and bounded grid key. The implicit grid and width-list baseline are in nominal. Add periodic geometric and mapped, bounded uniform explicit-width, ratio-one and map-identity, and genuinely graded bounded geometric and mapped variants. Use 64 producer shards as a separate installed CI job family. |
| control | 62 | Run the exact cases indexed by the control keys on both product executables, including both legacy check spellings and the tested refusal or interruption condition. |
| temporal | 6 | Use f9_temporal_campaign for the fixed mapped physical-v2 cases. Keep the two 128-step rows explicitly conditional under the existing stop rule. |

A batch may satisfy multiple boundary keys from the same case only
when each realized boundary branch is independently checked in the
same verified full step array. This is equivalence by common replay
input and verified visit, never equivalence of different byte
identities. The alias check and invariant_domain spellings share one
normalized key through their existing common decoding clause and
retain explicit execution controls. Distinct producer inputs and
affine variant case bytes have their own batch receipts, including
when realized geometry agrees. The affine case recipes call build
and then noncontact_copy_owner on the transformed case for every
copy-owner group at both first and high order. Leave the untransformed
companion as returned by build. Bind the required receipt to the
post-adapter canonical case bytes. On the archived rectangular,
graded and cyclic WENO tuple, the unadapted digest
04b922f47a8b780f64c969fc203b6e7c568757b4993b00487d641d2bf1b1eef9
records the historical refusal. The adapted digest
7421bd462313e2e513af255d1a2d91de79a6dc1825ccbc5c401dd921ccecb7ae
names the case recipe and carries only the evidence actually earned. A first-order affine execution may
use the polygon block without taking the normalized polygon
fixture's separate receipt.

For the three broad installed job families cap each CI shard at
six hours, native commands at their frozen cap and cgroup memory at
8 GiB with swap disabled. Assign case groups by sorted selector
tuple with shard index modulo the declared shard count, retaining
the exact variant partition for affine rows. Record the assigned
keys with the artifact hashes. If a shard exhausts the job budget,
retain completed keys and deterministically divide its remaining
ordered case groups at the midpoint into two separately identified
shards. Keep full coverage and original case bytes in the aggregate
gate and record the time and memory evidence. No outcome is promoted
from a planned group or a persisted digest alone.

The common-time science row uses the indexed rectangular physical-v2
8 by 8 meshes with time-dependent far-field data. Freeze the same MUSCL
and WENO 32- and 64-step cases, and preserve the original conditional
128-step trial at dt=1/1024 if the first pair misses. The 32- and 64-step
traces have 96 and 192 FE visits respectively. Periodic Cartesian and
sheared tests remain separate provider controls.

The native batch succeeds only if the same execution that regenerated
and matched the entire compact parent emitted every ordinary record in
order before its compact projection. Preserve each FE visit and pure SSP
combination, including states, exact clock words, ordered applied
transfers, per-patch signed entries, weak and direct low-endpoint
budgets and completed step ledger. Bind the collector to the replay
receipt with a Lean statement and an independent projection check.
The executable uses the existing compact schema, dimension, executable,
mesh, case, canonical digest and regenerated-body checks before
persisting evidence. The weak residual result retains its admissibility,
enclosure and exact-label hypotheses. Preserve the existing
binary64-replay level and guarantee flag.

Return the versioned complete batch envelope with its verified status
and level, exact parent trace SHA-256, mesh hash, case and executable
hashes, exact count, and contiguous per-step outer and inner indices,
canonical full-step digests and complete ordinary records. The recipient
binds the envelope and the same-command successful replay response to
the actual supplied artifact, case and executable. Bounded-read the
receipt, verify every full-step digest and compare the entire
independent compact projection, including visit kinds, order and
commitments and temporal and state links. Use the same full_receipt
and stage-comparator framework. The temporal reader performs the
complete independent stage and completed-step checks together with
its frozen FE scale and final-density comparison. It has one native
replay after capture, via batch, and it has no separate plain replay.

The public entrypoint is the existing case and verify invocation with
the additional flag --f9-expand-all-steps and --output DIRECTORY.
Existing single-step syntax and parsing remain independent.
Return the same replay refusal where it occurs before the expansion.
If expansion size exceeds its own bound while evaluating the run,
stop collecting expansion rows, finish checking the original compact
run and give precedence to a subsequent native replay refusal or
parent mismatch. If those checks pass, report the expansion limit.
Persist by same-directory atomic rename from an isolated or uniquely
owned staging path. Before rename, failed verification, failed write,
cap exhaustion and interruption preserve the previous final bytes.
After successful rename the final file is the complete new batch.
Interruption in the window before a successful command result may
leave that complete batch present. Treat it as unaccepted for the
failed invocation and require a subsequent verified command.
No rollback is attempted after the commitment point. Test both
interruption windows with the old and new artifacts' digests and
the recipient's actual command status, including a stale final file
and a correctly hashed new batch without a successful command.

The existing compact input limit and 256 executed-step maximum and
geometry limits remain. The canonical ordinary step payload must fit
64 MiB with one LF. The legacy single-step envelope keeps its separate
existing check. The new batch's single persisted output is bounded at
384 MiB including LF, the existing large spatial report scale. Count
canonical full pre-projection bytes and check the exact serialized
envelope before output. Verify the admitted and first-rejected byte
at bounded input, each per-step check, running aggregation and final
envelope, including an envelope-only breach. The 64-step batch has just
under 6 MiB per full step on average and a 128-step batch under 3 MiB.

Apply the 8 GiB no-swap and 3600-second native command limits already
used for the common-time capture and replay study. The short
single-expansion limits remain. Measure bytes, elapsed time and peak
cgroup memory separately for capture and verified expansion on the
exact installed runner before using the largest frozen case. Measure
recipient peak memory and independent stage audit time within the
six-hour science job. Use bounded staging if the in-memory case does
not fit. Distinguish compact input size, expanded payload size, peak
working memory and report-write errors. A cap failure is a recorded
resource failure.

Compare canonical full step bytes against ordinary and legacy
single-step exports at every index of one- and two-step cases across
both drivers and provider families. Exercise both SSP layouts,
adaptive shortening, zero steps, the variant census and the final
common-time thresholds. Keep the existing rehashed parent mutations
and exercise invalid and mixed flags, wrong dimension, actual
executable and case mismatch, ordinary and spatial input on both
drivers. The recipient must reject wrong kind, version, status and
identities, missing, extra, duplicate, reordered or shifted steps
and visits, outer/inner disagreement, incorrect step hash and
truncation. Mutations with repaired step hashes must still fail
stage commitments or the complete independent projection. Preserve
native and oracle-level weak-field deletion, altered-bound and
forged-exact negatives. Retain the original time step, amplitude,
end time, FE scale, thresholds and reference outputs. No prospective
causal execution is authorized by the batch amendment.

### Case recipes, receipt credit and recoverable shards

The exact join is defined by assignments.py. Run it beside census.py
against the source pinned in source.txt. It hashes each sorted
key-and-recipe pair, reports the number of unique assigned case groups
and bounds each group's selector multiplicity in assignments.tsv.
A recipe resolves to the same case builder already named in the
witness table. Supply its full geometry, branch family, reconstruction,
limiter, correction, speed, integrator and schedule parameters, then
set the compact evidence profile. Stage the generated case bytes
canonically. The equivalent ordinary test case differs only by its
evidence-profile selector. The source and independently computed
observed branch and profile attachment are checked from the actual
verified visits, along with binary, case, parent and batch identities
and the entire projected trace. The declarative join cannot confer
coverage on a route not observed in the installed executable.

Use the pressure-family case to credit the symmetry key, including
for indexed affine recipes. Other families' incident symmetry faces
are still checked and recorded, and cannot replace that assigned
witness. A single verified subsonic or supersonic run credits its
separate ingress and egress keys if both were actually realized. For
affine first order independently check the companion's input mesh
under the pinned coordinate matrix and cycle, its vertex and centroid
positions, determinant-weighted volumes, cofactor areas, oriented
incidence and output patch law and clock. Accept the actual checked
polygon provider when the previous ordered quadrilateral predicate
fails. Use the actual observed geometry and this companion witness
rather than the high-order tensor_geometry assertion to bind its
separate variant record. An invalid transformation, missing face or
wrong corner order invalidates that case.

Producer recipes take the same normalized base case, changing only
its grading field according to the existing check_f9_blend_grading
formulas. Generalize equal-width entries to 1/N and use the case's
own count; retain geometric ratio one, ratio 9/8 and the identity and
(x+x²)/2 map as named. Require decoder rejection of incompatible
selector fields and independent realized width, center, interface and
hash checks on the actual solver mesh. Distinct case bytes never share
a receipt. Keep the existing ordered-regime and high-only negative
corpus from f9_amendment_inventory as separate CI requirements.

The 62 controls apply the following recipes in both dimensions.
Use the staged f9-compact-check-alias-1d-compact and 2d counterpart
for the spelling control. Use the periodic lowest-order legacy
endpoint fixture on the 8-cell uniform line or 8 by 8 Cartesian
grid, with FE fixed CFL and zero requested steps, for the empty
batch. For legacy parity and all general-purpose mutations use the
same periodic first-order data with legacy endpoint FE and two
fixed dt=1/4096 steps. Ordinary and compact use identical inputs.
For the spatial-profile rejection set the case profile to spatial
and supply the known compact parent, invoking the batch command.
For wrong dimension invoke the opposite driver on the original
compact parent and request. Wrong case changes the case description
bytes only. Wrong executable uses an actual differing binary identity
or a rehashed differing executable field in the supplied parent
where no second build is available. The recipient must observe a
refusal in both identity controls. The mixed-flag control supplies
both batch and old single-index options and demands command refusal.
The rehashed parent mutation flips an actually used stage transfer
word. Other recipient rules change the envelope/path-dependent datum
currently under test, recomputing the hashes of altered nested
records as needed to exercise projection and completion checks.
Use the installed matched-and-different far-field cases for the
weak negatives, retain their actual rejection assertions, and on
2D reuse the weak receipt on indexed tilted or rectangular faces
through the same conditional comparator. A write failure presents
an existing nondirectory as the destination directory. Exercise
the two interruption windows in the same commit helper by controlled
process failure before rename and after rename but before success,
then validate invoked status with independently recorded bytes and
a stale and freshly committed artifact. Keep these fault hooks
outside the installed executables. The four size controls test the
same size arithmetic at the exact limit and first byte over and
include the actual complete envelope check above the raw steps.
Replay failure and parent mismatch retain priority over export cap.
The 32/64/conditional 128 fixed times use the unmodified production
temporal generator, preserving all independent checks.

A shard uses an immutable preassigned ordered group manifest.
Before admitting a case, allow both prescribed worst-case native
command limits and five minutes for recipient and evidence
finalization before its six-hour CI deadline. Adopt the existing
3600-second worst-case limit per command where a tighter prior cap is
absent. Finalize every completed case independently with a canonical
receipt and a verified archive digest before marking it complete.
Persist its terminal state with phase, command status, native and
recipient verdicts, and committed file identities. Publish each fixed
checkpoint of up to 16 case groups before starting the next, with
a final always-running upload of the completed checkpoints. An
abruptly interrupted upload leaves the affected checkpoint open
unless its immutable uploaded artifact independently verifies.

Each assignment manifest has a canonical SHA-256 over B, H, T, the
family, variant and shard slot, and its ordered array of
(group ID, sorted selector keys). A group ID is the digest of its
exact case recipe and normalized sorted keys. Each case receipt
binds the manifest SHA-256 and group ID in addition to the case,
executable, parent trace, published batch and case archive hashes.
Checkpoint envelopes also bind the manifest SHA-256, ascending
checkpoint number and sorted committed group and receipt digests.
Each final upload carries the list of prior checkpoint envelope hashes
and their uploaded artifact IDs, plus terminal records not uploaded
in an earlier checkpoint. An aggregate recomputes and compares the
case, group, checkpoint and archive bindings rather than trusting a
job's exit or artifact name.

After the soft deadline or an interruption, form the ordered retry
remainder by deleting committed and independently verified groups
from the exact parent assignment. Keep terminal refusals or breaches
explicitly open, out of the automatic split. For k≥2 pending groups,
the left child receives the first floor(k/2) and the right child the
rest. Each child's manifest binds the parent and root manifest hashes,
the exact remainder digest, depth and side (left or right), and its
ordered groups. The aggregate derives both expected children,
requires a disjoint exact union, and verifies committed child keys
against that manifest. A pending singleton receives at most one
child manifest tagged singleton-retry with the same exact group and
source. If the singleton retry has a terminal failure or loses its
receipt, retain the key open and stop splitting it. Reject extra
keys, duplicate credit and gaps when reconciling parent and children. Completion is the exact total verified covered set from
committed receipts, independent of the exit of a superseded shard.
Every missing receipt, terminal timeout, runtime cap, unexpected
native refusal, bad digest and independent-check failure remains
open. Include the producer and first-order variant shards in the
same aggregate. The archived affine pilot's ambiguous entropy defect
remains a refusal, with no credit for the positive tuple until an
independently verified installed witness qualifies.

### Skip a wholly empty checkpoint audit matrix

The artifact pin requires two consecutive complete lists with
matching IDs, names and expiry flags. Both checkpoint and plan
markers count across all attempts. A successful pin that reports
neither skips the audit job matrix. The aggregate still compares
the complete assignment against the pinned metadata and any
available independent indices. It emits the full open set and
retry manifests if none have been verified. This result leaves the
coverage gate failed and credits zero groups.

The aggregate checks the live checkpoint and marker identities
after writing the reconciliation output. A late publication fails
the attempt. A retry derived from a stale remainder cannot earn
credit for a foreign descendant and must use a clean run if its
remainder has been invalidated. When any checkpoint or plan marker
is available, the existing independent audit applies.

### One installed producer for compact affine assignments

The ordinary affine inventory and the compact batch inventory share
345,600 compact affine selector keys in 230,400 groups. The plan
checks that the keyed partition and the ordinary case argument
tuples coincide. The batch runs the compact cases with the same
case builder and comparator and the affine producer's 4 GiB limit.
The affine ordinary shards continue to run stage and spatial cases.
The affine first-order producer and the independent post-download
audit keep their existing limits.

After verification, the aggregate binds the checked compact groups
to the exact base, head, tree and assignments. The affine campaign
credit uses that binding only when the compact affine partition is
complete. The core affine receipts retain their own controls. An
observed symmetry branch is credited only to the assigned pressure
group, while the other groups that require the branch still check it.
