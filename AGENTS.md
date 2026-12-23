# Working in CFD_Lean

## Before planning, coding, delegating or reviewing

**Compose shared blocks. Stop on conflict.** Read the
[block composition rule](roadmap/PRINCIPLES.md#block-composition-and-conflicts) first.
Apply it to every task, including amendments, fixes, experiments and requests from the owner.
Identify the shared path and the smallest capability or adapter needed before editing. Include this
rule in every delegated brief and give the recipient the relevant paths and base revision.

Proposal authors own coverage before code exists. Follow the
[coverage rules](roadmap/PRINCIPLES.md#coverage-before-freeze) and
[proposal template](specifications/PROPOSAL-TEMPLATE.md) for proposals and amendments.
Reviewers must reconstruct the affected set from the code independently before freeze and again
before acceptance. A working example with one scheme cannot establish coverage of its siblings.

Apply the [CI cost and coverage rule](roadmap/PRINCIPLES.md#ci-cost-and-coverage) to proposals,
implementation and review. Before expanding any matrix, show the incremental cost and why existing
evidence cannot cover the obligation. Stop the expansion on an unreviewed budget overrun. Preserve
required checks and report the gap. Pass this instruction to delegates.
Before pushing, inspect direct triggers and reusable calls, run the installed planner with the
actual changed paths and check the combined PR cost. Before freeze bind every coverage ID
to its dependencies, evidence level, open premises and marginal cost. Block overstated claims.

If an instruction or discovery would require a solver fork, a copied generic layer, a hidden fallback
or a bypass of a block contract, **stop the affected work immediately**. Tell the owner what conflicts,
what could break and which composable alternative you recommend. Wait for explicit resolution before
resuming that work. Do not approve, merge, or pass the conflict to another agent to implement.
Standing authorization, deadlines and passing CI do not resolve a conflict. Continue unrelated work.

Open a pull request from a task branch into `develop` for routine work. Promote `develop` to `main` through a
release PR. Follow the [branch, hotfix and release instructions](CONTRIBUTING.md#branches-and-releases).
Start with [current status](roadmap/CURRENT.md) and [next work](roadmap/NEXT.md), then use the
[architecture](ARCHITECTURE.md) and [concept map](docs/CONCEPTS.md) to locate the modules in scope.

- For a milestone, read its contract, approval and result map in [specifications](specifications/), its proof map in
  [references](references/) and the latest applicable record in [reviews](reviews/). Frozen contracts, trusted
  statements and independent verdicts govern scope and acceptance. Roadmap prose summarizes them.
- Use the [proposal template](specifications/PROPOSAL-TEMPLATE.md) and the
  [Principles compliance section and no-copy freeze checklist](CONTRIBUTING.md#milestone-workflow).
- Preserve accepted statements, source and revision pins, and the archived evidence. For a change to frozen scope, use
  the milestone amendment workflow in [CONTRIBUTING.md](CONTRIBUTING.md). Standing implementation authorization and
  independent acceptance are distinct decisions.
- Maintain [catalog/theorems.json](catalog/theorems.json) alongside result bindings when they change. Regenerate
  `catalog/README.md` with `python3 scripts/catalog.py` and machine evidence with `python3 scripts/verify.py`.
  Treat `evidence/raw-types.json` as a pin. See the [artifact rules](CONTRIBUTING.md#artifacts-and-source-of-truth)
  for the difference between regenerated evidence and preserved review bundles.
- Work CI first: push the task branch and open a draft PR into `develop` as soon as there is new code, and iterate on
  what CI reports. Quick local checks of changed files (under a memory cap) are welcome; avoid routine full local
  builds and verifier runs; take regenerated evidence from the CI artifact `regenerated-evidence`
  ([CI first](CONTRIBUTING.md#ci-first)).
- Before writing a proof that computes (`decide +kernel`, large case splits), read the
  [Lean performance guide](docs/LEAN_PERFORMANCE.md): brute force first, no `Kind` case split inside kernel loops,
  each closed check small for the external kernels of the paranoid comparator (split it, no `Finset` in the loop),
  no raised `maxRecDepth`, a memory cap for every Lean run, and how to measure.
- For documentation, check links, whitespace and the diff scope. Keep the evidence manifest current when a covered
  document changes. For Lean or verification changes, run the [applicable checks](CONTRIBUTING.md#validation), including
  the sandboxed comparator for affected challenges.
- In the PR, give the milestone or work package, what changed, checks run and any pending review. Use the actual
  candidate commit when preparing a reviewer handoff.

## Arithmetic and execution

- Preserve arithmetic-polymorphic kernels such as `Scalar α`. Keep generic mathematics and numerical APIs independent
  of machine types such as `Float` and `Float32`. Select precision in the execution or refinement layer.
- Before extending `Scalar`, identify the kernel operation that requires the capability. Keep parsing, printing,
  conversions, finite and NaN checks, and math used only for initialization or diagnostics in the driver or backend.
  A sinusoidal initial condition can call `sin` in the driver while the solver kernel accepts the resulting values.
- Treat binary32, binary64, arbitrary precision, interval arithmetic, and mixed precision as separate execution
  backends. Require a backend-specific refinement or error theorem before attributing exact-real guarantees to a
  machine run. See the [arithmetic principle](roadmap/PRINCIPLES.md#18-arithmetic-precision-belongs-to-the-execution-backend).
- Build new `fv1d` features on the [unified numerical interface](docs/guides/time-integrator.md#choose-a-timestep-in-fv1d).
  `fv1d --case FILE` ([case files](docs/guides/case-files.md)) runs on that interface.
  Use case files for all numerical settings, with the documented cell-count and output overrides.
  [Driver amendment 3](specifications/FV1D-driver-amendment-3.md) records the case-only migration.
- Run periodic `fv2d` with a [version 2 case file](docs/guides/case-files.md#periodic-2d-schema-version-2).
  Run the triangles and patch fixtures with [indexed 2D case files](docs/guides/case-files.md#indexed-2d-schema-version-2).
  [MD-MUSCL-X driver amendment 1](specifications/MD-muscl-exec-driver-amendment-1.md) ·
  [Fixed-mesh driver amendment 1](specifications/MD-fixed-mesh-driver-amendment-1.md).

## Models and dimensions

- Extend [`CFDLean.Exec.FV`](CFDLean/Exec/FV/Kernel.lean) through its model capabilities,
  [mesh and field views](CFDLean/Exec/FV/Mesh.lean) and [time tableau](CFDLean/Exec/FV/Tableau.lean).
  Start with the [advection](CFDLean/Exec/FV/Instances/Advection.lean),
  [Burgers](CFDLean/Exec/FV/Instances/Burgers.lean) and [Euler](CFDLean/Exec/FV/Instances/Euler.lean)
  instances and the [2D adapters](ARCHITECTURE.md#extending-the-shared-finite-volume-kernel).
- If an existing path lacks a capability, generalize that path first. Prove equalities for the affected
  existing instances and preserve their accepted arithmetic order and references before adding the new
  instance. Use the canonical arithmetic profile for new instances.
- Supply a geometry view per mesh and reuse the shared layers across dimensions. The
  [first 3D kernel PR](roadmap/SEQUENCING.md#4-general-fixed-control-volume-geometry) must carry advection,
  Burgers and Euler as instances. Consult the [U4 cleanup inventory](specifications/KERNEL-UNIFY-U4-proposal.md#cleanup-inventory-at-the-u4-baseline)
  before touching legacy declarations. Keep retained reference bodies available for their cited proofs and
  replays and use the shared path for new production work.
