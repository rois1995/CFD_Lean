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
