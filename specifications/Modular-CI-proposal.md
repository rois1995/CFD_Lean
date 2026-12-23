# Modular CI before F9

Freeze the scheduling change on develop 98f84d28d085af39997b4497ff01f4873f573c86,
including the policy and proposal checker from #427 (791bba32). Deliver on that PR.
No new scientific result or result map. Preserve every existing claim and threshold.

## Principles compliance

Apply [composition and CI](../roadmap/PRINCIPLES.md#ci-cost-and-coverage),
principles 1, 7, 11, 14 and 18 and [sequencing](../roadmap/SEQUENCING.md).
One planner feeds existing installed runners. Preserve their independent receipt checks,
baseline pins, memory scopes, comparators and release gate. Never infer dispatch from a theorem.

## Block coverage

- No block impact: schedule existing installed commands without changing numerical paths or their contracts.

## CI budget

- Baseline: #426 and #427 Actions attempts below. Unknown auxiliary invocations require bounded measurement.
- Evidence: frozen matrix rows and installed receipts, dependency closure and negative controls below.
- Preflight: python3 .github/scripts/ci_plan.py with stage and changed paths, reject excess before expansion.
- Push: jobs=2 runs=0 runner-min=90
- Component: jobs=100 runs=10000 runner-min=3000
- Candidate: jobs=100 runs=10000 runner-min=3000
- Release: jobs=200 runs=30000 runner-min=9000

These are admission ceilings, including builds, independent audit, aggregation and zero automatic
retries. Replan every retry. A branch push alone costs zero, a develop push includes docs and cache.
For three simultaneous components reserve at most 300 jobs, 30000 invocations and 9000 runner-min.
A new block must declare incremental cost against the same base (default ceiling 1 job,
10 invocations and 30 runner-min within the total, otherwise refreeze). Split generation from
replay and report verifier work separately. Include unchanged workflows in event totals.
Use conservative bounds for nested controls and unknowns block expansion outside a bounded pilot.
Retain existing timeouts, storage and memory limits per case, budget batches by summed deadlines
with setup margin. No extra parallel processes. Report measured resource data where available.

## Historical measurements

For head 7f2d5382 (PR #426) enumerate Actions runs by head SHA and paginate
GET actions/runs/{id}/jobs?filter=all for attempt 1. The earlier snapshot had 685 checks
including 490 F9. The final job records include late audits and cancellations.

| Scope | Jobs | OK | Failed | Cancelled | Skipped | Assigned | Runner min | Sum wait min | Span min |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| #426 |943|256|234|452|1|560|35633.80|137515.55|897.88|
| F9 run 51162051798 |747|76|234|437|0|380|34952.97|137208.42|897.88|
| F7 run 51162051627 |47|47|0|0|0|47|48.30|75.95|15.47|
| #427 runs 50893553431 and 50893553434 |2|2|0|0|0|2|24.17|56.60|52.28|

Use completion minus start and start minus creation for assigned jobs only. Span runs from
first creation to last assigned finish. These estimates exclude unassigned waiting and billing
rounding. The API does not measure solver counts, peak RSS or bytes per case. The F6/F7/F8
installed contracts list 111/78/74 commands before runtime controls. No completion inferred.
The F9 compact census has 345600 affine, 8640 affine-first-order, 62 control, 78048 nominal,
86592 producer and 6 temporal keys. Keys, recipes, invocations and replays are distinct.

## Executable crosswalk and pins

Enumerate specifications/CONTRACTS-FV-{LONG-HORIZON,EULER-FACE,EULER-BOUNDARY}-matrix.json
at the reviewed tree. Each rows[].id binds its entire row (claim or claims, kind, expected,
commands, fixture, limits and configuration), respective contract and result map, and
existing row runner and audit. All installed rows are mandatory whenever selected.
F6 development-baseline stays in f6_historical_baselines.py. Compare exact ID sets with
f6_matrix.py --identify short and campaign, f7_matrix.py --identify and
scripts/check_f8_installed.py --identify. Group sequentially with distinct fresh installs,
receipts and per-ID exit status. Missing, duplicate, stale and cancelled rows fail reconciliation.
Preserve separate build per distinct installation including baseline, share across batches.
No cross-run scientific credit. Reuse requires trusted equality of source and transitive imports,
dependencies, toolchain, platform, binary, input, configuration, arithmetic, workflow and verifier.

Retain existing PR trigger coverage, include shared build inputs, imported Lean modules and
runner dependencies transitively. Unknown dependencies expand conservatively or block.
Keep component selection at contract granularity. Cumulative reconciliation covers all affected
contracts and prior mandatory checks. Release calls every existing release workflow.
Keep unrelated fixed checks and archived manual workflows intact. No new scientific axis.
The migration pilot measures the new bounded installed groups on this PR against historical jobs,
without redispatching any old matrix or F9. Limit to one attempt, 100 jobs and 3000 runner-min
estimated, excluding unrelated campaigns. Check all direct and reusable triggers before push.

For every new coverage ID require dependencies, compatible route, theorem with domain and
hypotheses or explicit gap, arithmetic and rounding, executable and binary binding, result,
positive and negative controls and stage. Separate proof, individual verification and experiment.
Reject full certification with a missing link, including the P2 mixed derivative bound assumed
externally for unequal dx and dt without inclusion proof. This negative checks claim strength only.

## Acceptance checks

Test single-block, common input, workflow and unknown paths, obsolete evidence, missing obligations,
failure, cancellation and overruns. Compare real historical statuses by ID and synthetic fault
injection. Report observed savings separately from estimates. Require exact independent FREEZE
and ACCEPT and green Integration checks / Lean verification. No override.

Exercise 7f2d5382 only in an isolated local snapshot. Compare geometry, affine, nominal,
science, batch and audit assignments with the original workflow and compact census. Preserve
checkpoint action, retry semantics, artifact and audit dependencies. The future F9 owner must
replace both PR and develop push triggers before publication, reconcile historical proposal
records by immutable identity, budget the full campaign afresh and prove installed outcomes.
The old F9 run exceeds admission limits. Block it. No F9 source, campaign or approval here.
