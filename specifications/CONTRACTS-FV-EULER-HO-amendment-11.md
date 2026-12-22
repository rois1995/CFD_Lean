# F9 · Preserve three transfer-rounding refusals and verify their dispatch on separate inputs

Request an independent freeze of three pairs of original and prospective
inputs. The baseline is component #429 at
`24ae66c2748d0a0904d2b4c86b51110c5299ecba`, tree
`a273d259a71ce893418c49c41b7816a501f2ab5f`.
Apply [amendment 9](CONTRACTS-FV-EULER-HO-amendment-9.md)'s two-role
assignment to the three records previously outside
[amendment 10](CONTRACTS-FV-EULER-HO-amendment-10.md). Preserve its
[ten-case follow-up](CONTRACTS-FV-EULER-HO-amendment-10-open-ten.md)
and all other frozen outcomes. The
[F9 result map](CONTRACTS-FV-EULER-HO-results.json) remains in force.

## Principles compliance

Apply [block composition](../roadmap/PRINCIPLES.md#block-composition-and-conflicts)
and the [boundary framework](../roadmap/SEQUENCING.md#6-boundary-condition-framework)
at the existing stage entry. The case files instantiate the same line
geometry and provider, ideal-gas Euler, componentwise WENO-JS5, Rusanov
policy, exterior-data or prescribed-transfer boundary law, reconstruction
budget, scatter, SSP tableau and adaptive clock in both roles. Replay and
receipt aggregation consume the same contracts used by A9 and A10.
The input changes are confined to prescribed density. No numerical block
or mathematical statement changes. The path has the same binary64
arithmetic and exact decode, interval enclosures and failure semantics.

## Block coverage

- Inventory: 24ae66c2748d0a0904d2b4c86b51110c5299ecba, enumerate the installed keys with f9_amendment_inventory.campaign_keys, filter secondary regimes as f9_nominal_campaign.cases does, then verify the original shard-25 ordinal, full key set, canonical input digest and nonmembership in the existing receipt registry. Reconstruct the native dispatch through f9_compiled_amendment_routes.installed_rows and the ordinary and compact ownership audits.
- Cases: far-field-13625, open-in-20505, open-out-20505, open-in-20537, open-out-20537, inherited
- Cover: far-field-13625 | bounded Euler line, far-field at both patch incidences, WENO-JS5 and wave-bound Rusanov, SSPRK3 adaptive final-time scheduler, f9-stage-v1 | original refusal at step 0 FE 1 cell 7, full positive replay with both original patches, high-order transfer activity and all native and independent budget controls
- Cover: open-in-20505 | bounded Euler line, west subsonic open inflow, WENO-JS5 and legacy Rusanov, SSPRK2 adaptive final-time scheduler, f9-stage-v1 | original refusal at step 0 FE 1 cell 0 and matching positive inflow visit, high-order transfer activity and signed budget
- Cover: open-out-20505 | same input as open-in-20505, east subsonic open outflow | require the positive outflow visit, original prescribed pressure law, high-order activity and signed budget before crediting either regime
- Cover: open-in-20537 | bounded Euler line, west subsonic open inflow, WENO-JS5 and wave-bound Rusanov, SSPRK3 adaptive final-time scheduler, f9-stage-v1 | original refusal at step 0 FE 1 cell 0 and matching positive inflow visit, high-order transfer activity and signed budget
- Cover: open-out-20537 | same input as open-in-20537, east subsonic open outflow | require the positive outflow visit, original prescribed pressure law, high-order activity and signed budget before crediting either regime
- Cover: inherited | all other compatible claims and native owners, including the compact profiles | keep the existing case bytes, roles, controls, thresholds, overlap checks and cumulative coverage

These are five distinct stage selector keys and three original
assignments. The two open provider cases each realize two required
regimes from one input. The compact profile retains its own assignments.
A compact receipt does not discharge one of the five ordinary selectors.

## Claims and hypotheses

### Original negative role

All three original byte strings refused under the current exact build.
The exit code is 2. At step 0 and FE label 1 the reason is
`entropy-budget-exceeded`. The incidences are cell 7 for 13625 and
cell 0 for 20505 and 20537, with no numerical trace or guarantee issued.
Authenticate the entire tuple and the case and executable digests.
Retain all three original inputs as mandatory negatives.

The independently recalculated residual is positive even with the
exact update from the decoded native transfers, approximately
$7.24\times10^{-20}$, $5.44\times10^{-20}$ and
$5.28\times10^{-20}$, respectively. Recomputing the transfers on the
same fixed decoded node states, rates and timestep gives negative
residuals. The direct subsonic inflow calculation includes the
corresponding change in its entropy charge. This is a fixed-stage
counterfactual. The reported original role is a binary64 refusal.
No fixed-stage sign is transferred to a positive run. Assign these rows
the separate cause `transfer_rounding_individually_proved`. Its native
reason is `entropy-budget-exceeded`. A strictly positive residual with
the decoded native transfers and exact update, and a strictly negative
residual with exact transfers on the same recorded operands, distinguish
this cause from the last-update-only and strictly positive pair causes
in A9. The original fixture and tuple remain mandatory for the negative
role regardless of that classification.

### Positive role

Replace the nonconstant top-hat density with the same affine contact
for all three paths. Use $\rho(x,0)=1+x/32$ and
$\rho(x,t)=1+(x-t/4)/32$ for the prescribed far-field states and west
open inflow. Preserve pressure 1, velocity $1/4$, the east open
pressure-only data, all boundary types and the fixed case parameters.
The density slope is the frozen dyadic slope already used in A10.
The speed is the original contact speed of these three inputs. Keep each
original CFL policy, $\mathrm{CFL}=1/32$, cap $1/8$, and final time
$1/4096$. The WENO options, mesh, dimension, report profile and SSP
tableau remain byte-identical.

The affine profile changes the adjacent initial density by $1/256$
on the eight-cell line. Its mean on each cell is its midpoint value.
On the prescribed space-time strip the density lies in
$[524287/524288,33/32]$, and the squared boundary Mach number is at
most $11/256$. The exact initialized and prescribed contact states
are therefore positive and subsonic, with the original velocity sign.
At fixed pressure and velocity the entropy density
$-\rho\log(p/\rho^\gamma)$ has second derivative $\gamma/\rho$.
For a genuine convex average of distinct densities this supplies
strict Jensen slack. The smooth nonzero slope avoids the old constant
boundary plateaus and provides a reason to expect a nontrivial high-order
transfer. These are statements about the specified exact contact data.
WENO reconstruction in binary64, subsequent numerical states, the
realized boundary regimes and all fully discrete entropic claims
require their existing native and independent checks.

Results `F9-BLEND-RECON-BUDGET`, `F9-BLEND-RECON-FE` and
`F9-BLEND-RECON-SSP` keep their mathematical hypotheses. Native and
campaign credit remains under `F9-BLEND-RECON-NATIVE` and
`F9-BLEND-RECON-CAMPAIGN`. Each positive is evidence for its own
input and its observed path. The frozen accuracy, activity,
conservation, positivity and boundary-accounting obligations remain
unchanged.

## Executable crosswalk and pins

The source inventory binds each historical index to the same primary case
constructed by the existing nominal factory. The ordinary shard is 25.
A successful pair can transfer its ownership to the existing
`nominal-refusal-stage` family. Use the existing assignment and retry
protocol, the existing independent receipt verification and the compiled
`fv1d --case FILE --output DIR` and stage replay of A9 and A10. Preserve
full branch sets and their unique keys. Compare the original and positive
file after masking precisely the permitted density fields. Before any
combined credit, independently bind the original refusal and the
positive case to one frozen group and the candidate's actual executable.

Use a separately pinned A11 registry, following the A10 fixture
reader. Map each preregistered `ordinal` to `archive_index`, and its
full `selectors` to both `keys` and `credited_keys`. The latter
sets contain exactly five distinct selectors in total. Check all six
input digests and all five keys for disjointness with A9 and A10.
Check the new cause and expected status against the pinned archival
records. The combined registry contains 65 pairs. The
`nominal-refusal-stage` family rises from 60 to 63 pairs
(120 to 126 roles), and `nominal-refusal-compact` retains two pairs.
Prepend to the existing `assignment_order` sort key a discriminator
that sorts A11 rows after every A9 and A10 row. Keep the existing
fields and order within those groups. The A11 stage pairs then
occupy positions 60, 61 and 62 (zero-based), in slots 28, 29 and
30. The 32 nominal slots still receive at most four stage roles each.
The `test_f9_batch_plan.py` count increases from 120 to 126. A
regression recomputes the ordered `[slot, original_sha256]` vector
of the first 60 stage pairs, where slot is ordinal modulo 32.
Reject any difference from the pinned baseline, including changes
that keep the aggregate count. Preserve existing group identities
and their separate roles. Candidate-scoped manifest digests retain
their normal base, head and tree binding.

Extend the independent density oracle to the preregistered
`advected-affine-subsonic-contact` data with initial density
`1+x/32`, external density `1+(x-t/4)/32`, velocity `1/4` and
pressure 1. Reuse its decoded initial-cell and recorded
boundary-sample checks. Require the exact case digest in each
receipt, and compare the prescribed density to the oracle at
the recorded position and clock. The high-order activity criterion
is the existing `high_transfer_branches` check, with an actual
high-order transfer in the visit and the required branch's
available high endpoint. The signed boundary transfer has its
separate existing comparator.

| Original ordinal | Original SHA-256 | Prospective SHA-256 |
| --- | --- | --- |
| 13625 | `6c60cd094e8df2b248c216807046ba08c220663cc7137b188b5a058660684b7d` | `5f3448d3b0df01db25acd563dcc61574a44e0fcfd10ea60d136d50779b7ee868` |
| 20505 | `e1b2ea0dcbf8d6274bef56f2039fadbc02d1fe9a9b1f1a5985dbfe83766da65f` | `43ac65a1ca63590c26f2c9ff1d1b2611f419add5bf21ddfba9d4bcde01bb3ec5` |
| 20537 | `019da27dd6bc64c98655b05ce388172868455ab39714aa976b6d862f615dde9a` | `940cc4408fc8b62c421f90e0d919f263ce598db5453537b5aee744a4a54823ad` |

Preregistered data SHA-256
`17cdbc009da6ddeae30da1e66e5f785f2a8ac21e43d370ba13dd9a1d5672b5c6`.
Deterministic generator SHA-256
`1573c40c194bc030c46a8fe46f2a0d917fd6dcfe172b5bf98ab2d1e2503eb205`.
Existing exact-binary negative diagnostic SHA-256
`e67d774011acb9c93bdc48a31c1430f8bdc058a2f7a3a346c756496408ecfc37`.
Its installed binary digest is
`0069f08b63714fdc6b41be88276ee2d6a39b0745eed1c26344e609f0c9f6b42d`.

The evidence manifests bind the fixed-input residual diagnostics,
assignment ownership and preregistration independently.

| Evidence | SHA-256 |
| --- | --- |
| `SHARD25-EXACT-FLUX-SHA256SUMS` | `4accd174128076a8b678f9669002473c69d20519e3853e23b714b6561ade68f1` |
| `f9-three-current-ordinary-assignment.json` | `0603e3bdc8dc5dc03e7fb86b6c8eb1408a1c25c1cb2091900518c15df2ab2f11` |
| `a11-prior-stage-slots.json` (canonical vector with final newline) | `881c8a19cea12f1a46eefdd71014e259792b6925ec9835d967114d6d01766f02` |
| `SHARD25-TRANSFER-ROUNDING-FREEZE-SHA256SUMS` | `7c23a10b57a82ec34a80c7464a5a4645fff690c6f550e4c010e0baa77c203a45` |
| `check-three-frozen-originals-installed-cgroup.py` | `47027fd96e26177d27fd5dd8dd5ffd78904b3d1b578c8143ea1b95bb11243915` |
| Canonical encoding in `scripts/check_f9_installed.py` at B | `62bd08d3e043865f36cf584fdafbf1352c29f89f23ea748201faf6d26a3cfbab` |
The original virtual-memory startup failures remain separately archived
and have no scientific disposition. Reuse an original-role result only
when tree, binary, case, environment and contract binding satisfy the
accepted identity rules. The cumulative pipeline still performs the
required checks on the actual candidate.

## Acceptance checks

Require independent FREEZE on this exact proposal and data digests
before the one preregistered positive invocation per group, on the
existing Linux x86-64 binary64 installed-product path. The local
attempts use one process, one Lean thread, a 4 GiB cgroup with no
swap and the existing 600-second case deadline. Use the existing
maximum verifier precision and no changed tolerance. Positive credit
requires normal completion, stage replay, applicable behavior for both
boundaries, high-order transfer activity, executed method and clock,
and all conserved and entropic comparators of the frozen circuit.
Record exact per-face and per-stage signed contributions. Preserve
input and executable binding and the existing comparable control for
a wrong recorded stage clock.

The independent receipt audit must reject each of a missing original
or positive, a swapped original, a changed speed policy or clock,
changed exterior density bytes, a missing required visit, a wrong
original tuple and an executable mismatch. Require the exact selector
set for a paired positive. Carry the prior A9 and A10 controls forward.
A refusal, resource failure, missing visit or inconclusive result
keeps its group open. One positive attempt per prospective input.
An unsuccessful result does not authorize another candidate input.
