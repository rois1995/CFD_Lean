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
- Component: jobs=120 runs=30000 runner-min=43200
- Candidate: jobs=120 runs=30000 runner-min=43200
- Release: jobs=200 runs=60000 runner-min=72000

These are admission ceilings, including builds, independent audit, aggregation and zero automatic
retries. Replan every retry. A branch push alone costs zero, a develop push includes docs and cache.
For three simultaneous components reserve at most 360 jobs, 90000 invocations and 129600 runner-min.
A new block must declare incremental cost against the same base (default ceiling 1 job,
10 invocations and 30 runner-min within the total, otherwise refreeze). Split generation from
replay and report verifier work separately. Include unchanged workflows in event totals.
Use conservative bounds for nested controls and unknowns block expansion outside a bounded pilot.
Retain existing timeouts, storage and memory limits per case. No extra parallel processes.
Reserve up to 360 minutes per hosted job for event accounting. Report unchanged workflows
in full, including BLK-HO (8 studies and existing cases). Keep required checks unconditional.
Enforce admission on the grouped work before expansion. An excess fails visibly and requires
redesign. No skip can satisfy an obligation. The pilot has separate tighter estimates.

Pack at most six rows and 90 minutes of row deadlines per batch, plus ten minutes setup.
F6 short and campaign stay separate. Frozen row sums are 1020, 220 and 620 minutes.
With at most 48 batches, three 130-minute builds, three comparators and three audits
at 360 minutes each, full serial upper estimate is 4890 runner-min before docs and integration.
For pilot estimation use 60 min per comparator and audit and 90 min for docs and integration
based on #426, giving 3180 min serial, below the 4500 ceiling. Report actual elapsed time
including queue separately. Allow 4 GiB per row resident, 16 GiB build envelope.
Estimate storage using 59 × 256 MiB trace + 98 × 64 MiB report allowances plus
three 2 GiB installs and 4 GiB for receipts and logs, below 32 GiB per installed event.
These are planning estimates, measure actual artifact bytes before repeating.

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
Reuse only the single staged build within its producing run, verified against revision and archive
digest. No scientific result from another run is accepted. A future amendment to enable results
reuse would need trusted equality of source and transitive imports,
dependencies, toolchain, platform, binary, input, configuration, arithmetic, workflow and verifier.

Retain existing PR trigger coverage, include shared build inputs, imported Lean modules and
runner dependencies transitively. Unknown dependencies expand conservatively or block.
Keep component selection at contract granularity. Cumulative reconciliation covers all affected
contracts and prior mandatory checks. Release calls every existing release workflow.
Test that benchmarks/ReviewCases/f7_matrix.py reaches F7, F8 and qualified-release.yml,
and that benchmarks/ReviewCases/f6_qualified_capture.py and euler_qualified_matrix.py
in that directory each reach qualified-release.yml. Preserve the F6 capture path exclusion.
Keep unrelated fixed checks and archived manual workflows intact. No new scientific axis.
The migration pilot measures the new bounded installed groups on this PR against historical jobs,
without redispatching any old matrix or F9. Limit to one attempt, 60 jobs and 4500 runner-min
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
The local expansion predicts 748 unique names, all 747 observed names matched and
the sole missing job was `F9 installed composition coverage`. Preserve the following nine
historical paths for budget adoption only, matching SHA-256 from 7f2d5382. Changed
content needs a budget. CONTRACTS-FV-EULER-HO-amendment-10-open-ten.md is a
supplementary record of open cases. Its suffix does not match is_proposal in
.github/scripts/check_proposals.py and it receives no exemption or closure credit.

```text
6eeeb45ca2a18e9df0579d658570432a89a426b8ca6dd996f6cc4e77109ac746  specifications/CONTRACTS-FV-EULER-HO-amendment-10.md
1f15fdd35381a632c47156c2364ce7a19a5616a0de8ac9db759c24e1d2bcdd54  specifications/CONTRACTS-FV-EULER-HO-amendment-11.md
e5961bd8409226644438fceebd28f846eb6922c09c0b412dd81d4c4e355a3d1d  specifications/CONTRACTS-FV-EULER-HO-amendment-12.md
418f2839029e1629b34410678dfcecdf0fa9c96b88599d24dfb3c7f1d9a6e485  specifications/CONTRACTS-FV-EULER-HO-amendment-13.md
7571bde49541e9b4c0bb130605b6005a4a20e8da18076488ddcba1e99f2389e2  specifications/CONTRACTS-FV-EULER-HO-amendment-5.md
a4781af695b37f05f26d252fce6230da7ff0dc1e741586adfdddad6f5b009ba7  specifications/CONTRACTS-FV-EULER-HO-amendment-7.md
90777414e581c743414a7155e8a696f7badb60141355751dddcf51bc6b8a41d9  specifications/CONTRACTS-FV-EULER-HO-amendment-8.md
d22e1facedeb4e37bc73f7954ee19e009ae2cbbde66957c29e17ac04d72b114b  specifications/CONTRACTS-FV-EULER-HO-amendment-9.md
0d8dd60c269de2bd70f728c203547a15ee0c91663e4b306e16feae909626644e  specifications/CONTRACTS-FV-EULER-HO-proposal.md
```

The old F9 run exceeds admission limits. Block it. No F9 source, campaign or approval here.
