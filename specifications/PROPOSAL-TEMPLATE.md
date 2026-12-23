# Milestone name

State the decision requested, the implementation scope and the baseline revision.
Link the paired result map and identify the prior accepted contracts.

## Principles compliance

Name the generic layers used or extended. Link the affected
[principles](../roadmap/PRINCIPLES.md) and [sequencing sections](../roadmap/SEQUENCING.md).
Explain how the proposal applies them and identify every design change for review.
Record why if the milestone affects no generic layer.

## Block coverage

Follow [coverage before freeze](../roadmap/PRINCIPLES.md#coverage-before-freeze).
Replace the illustration with real records outside code fences. Use one inventory line with a pinned
source and enumeration command or procedure, one comma-separated list of configuration IDs, then one
line per ID. The last two fields identify the shared path or violated precondition and specific checks.
Include evidence IDs for claimed guarantees. Use simple IDs with no spaces. Keep each record on one line.

```text
- Inventory: BASE_SHA, source paths and reproducible enumeration
- Cases: wall-fo, wall-muscl, weno-muscl-limiter
- Cover: wall-fo | shared wall transfer | FO replay and reversed-normal control
- Cover: wall-muscl | same transfer on limited trace | MUSCL replay and altered trace control
- Exclude: weno-muscl-limiter | slope limiter requires MUSCL | reject the WENO case at decode
```

For changes with no impact on numerical blocks use only `- No block impact: <specific reason>`.
An unimplemented compatible combination belongs in Cover. Include its missing work in scope.
Do not declare a subset complete. Stop and report any conflicting mandate before freeze.

## CI budget

Follow [CI cost and coverage](../roadmap/PRINCIPLES.md#ci-cost-and-coverage). Replace the example
with records outside code fences. Cite measured baseline costs and the evidence map, grouping,
invalidation rules and planning check. Use whole per-event ceilings for all triggered workflows,
including unchanged checks. Round estimates up. Use zero only for an absent stage or cost and
explain it. Active stages require positive job and minute limits. The candidate stage is mandatory.
Include simultaneous PR totals, marginal block cost, expected elapsed time, peak memory and
storage. Run `python3 .github/scripts/ci_plan.py template PATH ...` with the changed files.
Supply one Bind line per Cover or Exclude ID. Replace all examples. The fields are ID, level
(experiment, checked, conditional or certified), theorem or gap, domain, premises (closed or
open with a reason), executed route, binary identity, rounding, result, negative control,
earliest stage and invalidating dependencies. Reserve certified for complete chains with
qualified declarations and closed premises. Reviewers verify every link independently.

```text
- Baseline: <run or bounded pilot, jobs, executions and runner-minutes>
- Evidence: <coverage map, reused proofs, new controls and invalidation>
- Preflight: <planning command, cost model and overrun test>
- Bind: wall-fo | conditional | Wall.transfer | subsonic | open inclusion | wall test | build receipt | binary64 | transfer | reversed normal | Component | wall driver and oracle
- Push: jobs=N runs=N runner-min=N
- Component: jobs=N runs=N runner-min=N
- Candidate: jobs=N runs=N runner-min=N
- Release: jobs=N runs=N runner-min=N
```

Here runs counts solver invocations including replay. For a change with no block impact and no change
to CI work, use only `- Unchanged CI: <specific reason>` in this section.

## Claims and hypotheses

List each result ID with its hypotheses, arithmetic setting and evidence.
List the exclusions. Include a non-empty `principles` list in every result-map entry.

## Executable crosswalk and pins

Identify old entry points, the new bindings and the equality witnesses. Name the pins and
the required amendments before dispatch changes. Identify any exception to the shared
reconstruction, lift, transfer, scatter or time layers for independent review.

## Acceptance checks

List Lean witnesses, independent controls, native replays, failure cases and the exact
revision whose independent review freezes the scope.
