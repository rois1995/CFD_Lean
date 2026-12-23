# Contributing to CFD_Lean

Give the milestone or roadmap item, scope, and validation results in the PR description. The
[architecture guide](ARCHITECTURE.md) shows where code belongs. Match adjacent module, namespace and declaration
naming, and use [the root umbrella](CFDLean.lean) for new public library exports when applicable.

In the PR that completes a roadmap item, check it off with `- [x]` in [roadmap/NEXT.md](roadmap/NEXT.md).
For partial work, check off the completed deliverables and keep the overall item open.

## Branches and releases

- Base task branches on `develop` and target `develop` with the PR. [Integration CI](.github/workflows/integration.yml)
  builds the active package and drivers, runs the kernel audit, checks the current numerical fixtures and verifier,
  and compares committed evidence. A focused FP workflow runs for direct changes to the certificate sources.
  To also run the trusted challenges with the paranoid comparator on a `develop` PR, add the `paranoid` label to the
  PR. You can also start [the paranoid workflow](.github/workflows/paranoid.yml) for a branch from the Actions tab.
  On a PR it skips the paper-1 challenge (JST1) unless the PR changes paper-1 files, and it builds only the modules
  the selected challenges need. This check is optional, and the release PR runs it again with every challenge.
- Integration CI reuses the compiled modules of unchanged files from a build cache (restored from the same PR or
  from `develop`, which [Develop build cache](.github/workflows/develop-cache.yml) refreshes after each merge). Lake
  validates its saved build traces and rebuilds artifacts whose recorded inputs no longer match, so source and import
  changes invalidate affected modules transitively. Development workflows also cache native object files for pinned
  remote dependencies on the exact runner image. Release verification builds the package and its native dependency
  objects without the development caches.
- Promote `develop` to `main` through a release PR. [Release verification](.github/workflows/release.yml) runs the
  complete native certificate replays, paired comparisons, and every trusted challenge with the paranoid comparator.
  The required release check also enforces the FP and indexed materialization jobs. Use a merge commit for the release.
- The C3 retirement workflows are available on demand for the archived Burgers, generic FV1D and periodic stage
  comparisons. Routine PRs check the active dependency closure, driver fixtures and evidence pins through Integration CI.
- For an emergency fix, branch `hotfix/<topic>` from `main` and open a PR into `main` through the same release gate.
  Bring `main` back into `develop` through an integration PR after a release or hotfix to keep the branches aligned.
- Use PRs for all changes to `develop` and `main`. Update the PR branch against the target and resolve review
  conversations before merging.

### Owner override for CI

The repository owner `rois1995` can explicitly override required CI on PRs into `develop` or `main`.
Use `gh pr merge <number> --admin --merge --match-head-commit <reviewed-head-sha>` for the exact PR head reviewed.
This also bypasses GitHub's up-to-date check. On `main`, it bypasses the CI check of the release PR source, so verify
that the PR comes from `develop` or a same-repository `hotfix/` branch. Record the reason and any checks run in the PR.
Both branches still require pull requests and resolved review conversations, and block force pushes and deletion.

### Release tags

Tag a verified release with an annotated `vMAJOR.MINOR.PATCH` tag on its exact `main` merge commit. Record that commit,
the passing release PR and the catalog, specification and evidence paths in the release notes. Build `fv1d` from
the tagged revision for the release executable. Run a small case with the packaged binary and publish the
binary's SHA-256 file alongside it for public packages. For the qualified finite-volume release, publish source and
documentation through the ordinary reference tags. Keep the built tagged bundle, production qualification files,
signatures and bundle digests in the approved private distribution channel. Mark hosted unsigned review fixtures
as `not for distribution`. Scientific acceptance remains recorded in the milestone review records.
[Qualified release runbook](docs/guides/qualified-release.md).

Before opening the release PR, check the migration guide against the shipped case decoders, drivers and saved
manifest schema. Run the documented examples, regenerate the capability and import graphs, and build the
release candidate's documentation strictly. Keep compatibility claims within the scope of the linked native replays. The
[v0.3 upgrade guide](docs/guides/upgrade-v0.3.md) and [graph regeneration instructions](docs/graphs.md#regenerate-the-graphs)
show the current entry points.

### Release documentation

Select GitHub Actions as the Pages publishing source. The [release documentation workflow](.github/workflows/documentation-release.yml)
runs when a stable GitHub Release is published. It verifies the annotated tag against a merge on the first-parent
history of `main`, checks generated files, and builds the exact revision in strict mode. When the repository is
public, the workflow publishes that build to Pages. The site header shows the release tag and links to repository
artifacts use the release commit SHA.

To reproduce the tagged site from its checkout, install [the documentation dependencies](requirements-docs.txt),
run both graph checks, then build with the release label and commit SHA.

```bash
CFDLEAN_DOCS_RELEASE="$(git describe --exact-match HEAD)" CFDLEAN_DOCS_REVISION="$(git rev-parse HEAD)" python3 -m mkdocs build --strict
```

The curated site includes contributor documentation and graph exports. Its relative links support retaining older
release builds under versioned paths. Artifact links can require repository access.

## Architecture check for every change

Follow the [block composition rule](roadmap/PRINCIPLES.md#block-composition-and-conflicts) before
assigning, implementing or reviewing work. A conflicting instruction requires a stop and an explicit
report to the owner, including for urgent fixes. Carry the rule into handoffs and automated tasks.
In the PR, identify the shared block, the preserved callers and the checks for compatible substitution
and incompatible input. Explain briefly when the change has no effect on numerical architecture.
At proposal freeze and again on the final diff, verify the actual dispatch, contracts and evidence.
Withhold approval for unresolved conflicts even if CI passes.

## Milestone workflow

Every milestone proposal must include a **Principles compliance** section. Name the generic layers it
instantiates or extends, cite each affected [principle](roadmap/PRINCIPLES.md) and relevant
[sequencing section](roadmap/SEQUENCING.md), and explain how the milestone complies or identify the design
change submitted for review. Where no generic layer is affected, record why.
Use the [proposal template](specifications/PROPOSAL-TEMPLATE.md) and follow
[coverage before freeze](roadmap/PRINCIPLES.md#coverage-before-freeze). Under `specifications/`,
use `*-proposal.md` or `*-amendment[-N].md`. Integration CI checks coverage records on new
proposals and amendments, on edits to records that already contain a coverage section, and when
a historical record adopts one. Historical proposals and amendments without a coverage section
may receive editorial maintenance. Changes to frozen scope still require a new amendment.
Integration CI also checks for a non-empty `principles` list on each new result-map entry.
It checks declared sets only. The reviewer must independently verify completeness and applicability.

Follow the [CI cost and coverage rule](roadmap/PRINCIPLES.md#ci-cost-and-coverage). New proposals
and amendments must include the template's CI budget section. Existing records keep their historical
format until they adopt a budget. A change to a frozen plan requires an amendment. The proposal check
validates the declared records, not cost estimates or runtime enforcement. For work outside a milestone
record the same analysis in the PR before expanding CI.

Before recording any independent freeze, the reviewer must complete these checklist items in the freeze record.

- [ ] Principles compliance checked against the exact proposal head. The proposal identifies the layers and
  affected principles, justifies any exceptions, and records the disposition of each proposed design change.
- [ ] Record the independent inventory query, base revision, differences from the proposal and disposition
  of each exclusion. Check both new producers and new consumers. At acceptance repeat on the candidate
  and link the actual dispatch, proof obligations and test results for each compatible row.
- [ ] Recompute the planned matrix size and check the cost basis, reuse conditions, independent audit
  and per-event limits. At acceptance compare actual totals and evidence to the frozen plan. Test an
  omitted obligation and an over-budget plan before accepting an expanded matrix.
- [ ] Every new model is a capability instance and every new mesh is a mesh instance. Check for per-model,
  per-mesh or per-dimension copies of any generic limiter, reconstruction, lift, transfer, residual/scatter or
  time layer. Check combinations of flux, boundary, limiter, reconstruction and backend as well.
  Record the owner's resolution and independent design review for any deviation before freeze.

1. Read the current contract, result map, traceability and review record. For a new milestone or a change in scientific
   scope, record the proposed claims, hypotheses and exclusions, then freeze the approved scope and review checkpoint.
   Follow the [standing authorization](reviews/Standing_Authorization.md) and the approval record for the milestone.
2. Implement the agreed definitions and proofs. Bind the promised results to qualified theorem names and modules.
   Have an AI statement reviewer check each new or changed promised statement before merge. Where the milestone uses
   trusted challenges, check the trusted statement, bridge and comparator config together.
3. Run the checks below and record their results. For independent review, provide the exact candidate commit, frozen
   claims, proof map and replay instructions. Preserve the reviewer verdict with that revision.

The catalog uses `accepted` for independently accepted results, `pending` for implementation candidates awaiting
independent review, and `candidate` for contributions such as MC-N and JST1. A green build, a merge and an AI statement
review are implementation evidence. Record independent acceptance when the reviewer verdict is available.

## Artifacts and source of truth

| Location | How to maintain it |
|---|---|
| [Specifications](specifications/), trusted inputs and accepted pins | Frozen scope and trust records. Use a scoped amendment for an approved change and preserve earlier records. |
| [References](references/) and [roadmap](roadmap/) | Maintained navigation, proof traceability and plans. Use contracts and verdicts for exact scope and acceptance. |
| [Reviews](reviews/) and published replay bundles | Preserve the original payloads and hashes. Append later decisions and follow-ups as separate records. |
| [catalog/theorems.json](catalog/theorems.json) | Maintained theorem metadata that the verifier checks against promised results. Generate [catalog/README.md](catalog/README.md) with `python3 scripts/catalog.py`. |
| [Evidence](evidence/) | Regenerate active audit outputs and `SHA256SUMS` with `python3 scripts/verify.py`. `raw-types.json` is a pinned input to ordinary verification. A reviewed type change uses the verifier's `--record-raw-types` procedure and updates its pin. |

## Validation

For new or slow proofs, follow the [Lean performance guide](docs/LEAN_PERFORMANCE.md) (measured patterns for fast
kernel checks, memory cap, measuring build time).

For documentation changes, check relative links and run `git diff --check`. Review the file list for scope. If a document
is covered by [evidence/SHA256SUMS](evidence/SHA256SUMS), regenerate the manifest with the verifier and check the diff.

For `develop` PRs that only add or edit ordinary Markdown in `docs/`, `roadmap/`, `AGENTS.md`, `ARCHITECTURE.md`,
`CONTRIBUTING.md`, or `TODO.md`, Integration CI runs the link, anchor, whitespace, and checksum checks without building
Lean. Other changes use the active integration profile. Release PRs use the full release gate.

### Installed contract planning

Use `python3 .github/scripts/ci_plan.py Candidate --base origin/develop` on a clean committed
candidate. For uncommitted changes supply paths instead of `--base`. Use Component for a
stacked change, Push for the develop cache and documentation, Release for the full gate.
Run `python3 -m unittest discover -s .github/scripts` with Python 3.10+ and Ruby.
The [frozen plan](specifications/Modular-CI-proposal.md) gives the ceilings and measurement
method. The [PR planner](.github/workflows/installed.yml) selects whole installed contracts,
follows local Python imports and includes both drivers' Lean dependencies conservatively.
Each reusable build rechecks the budget and the native inventory before emitting any batch.
Check external workflow costs separately. The installed operation counters cover planned
row commands and supplemental controls. Compare actual receipts and all other job logs before
making any claim about total solver work. Always preserve separate comparator results.
Never use a branch name or a prior success to transfer a scientific result.

### CI first

Use GitHub CI as the main check for Lean, contracts and verification tooling. Push the task branch and open a draft PR
into `develop` as soon as there is new code, then iterate on what CI reports. Quick local checks of the files you
changed are welcome for fast feedback (`lake env lean Path/File.lean`, under the memory cap of the
[performance guide](docs/LEAN_PERFORMANCE.md)); avoid routine full local builds and verifier runs.

Generate the committed evidence with `scripts/verify.py`. Integration CI can regenerate it after a raw-type pin
mismatch, a verifier fixture failure or an evidence comparison failure. For a raw-type mismatch, CI records the
types and sets their new pin in the CI workspace before running the full verifier. CI uploads the
`regenerated-evidence` artifact for seven days after successful regeneration.

```bash
gh run download <run-id> -n regenerated-evidence -D /tmp/evidence   # run id: gh run list --branch <branch>
cp /tmp/evidence/* evidence/ && rm -f evidence/RAW_TYPES_SHA256.txt   # then review the diff
```

Check the diff before committing: the evidence must change only where the PR changed theorems. If `raw-types.json`
changed, it must contain only additions (or reviewed changes) for the PR's theorems; then set `RAW_TYPES_SHA256` in
`scripts/verify.py` to the value in the artifact's `RAW_TYPES_SHA256.txt`. Push again; the next run must be green.

### Generated documentation

Edit the [capability registry](catalog/capabilities.json), its cited evidence, or the Lean imports.
Run both generators and commit the updated pages and graph exports.

```bash
python3 scripts/generate_capabilities.py
python3 scripts/generate_import_graph.py
```

[Documentation CI](.github/workflows/documentation-ci.yml) checks committed outputs and builds the site
in strict mode. The [local documentation commands](docs/getting-started.md) use the same checks.
When hosted CI is unavailable, run the generators in `--check` mode, `python3 scripts/verify.py`,
`lake build` and `python3 -m mkdocs build --strict` on each applicable stack head. Apply the
[Lean memory cap](docs/LEAN_PERFORMANCE.md#6-run-lean-under-a-memory-cap).
Record the exact parent and candidate SHAs, pinned toolchain, command exit statuses and SHA-256 hashes
of the generated pages, exports and relevant registry or theorem evidence in the PR description or reviewer handoff.

### Local checks

For Lean, contracts or verification tooling, use the pinned [Lean toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json).
Run the following from the repository root. See the [shared verification workflow](.github/workflows/lean-verification.yml)
for the CI checks.

```bash
lake build
python3 -m unittest discover -s scripts -p test_verify.py
python3 scripts/catalog.py --check
python3 scripts/verify.py
sha256sum -c evidence/SHA256SUMS
```

The verifier builds the package and bridges, runs [KernelAudit.lean](KernelAudit.lean), and checks frozen contracts, the
catalog and pinned types. Inspect regenerated evidence against the PR's intended changes. When reviewing an already
published candidate, check its committed hashes before regeneration as well.

For a changed challenge or bridge, run the applicable `lake comparator --paranoid` config with the `bwrap` sandbox.
Use this command for B0.

```bash
lake comparator --paranoid --config Challenges/BurgersB0.comparator.json
```

For a driver or kernel change, also build `fv1d` and exercise the affected options. For a frozen Euler checkpoint,
follow its [replay instructions](references/Euler-Milestones.md). Whole-build `lake check --paranoid` is reserved for an
explicit request, as the external checkers can require substantial RAM and time.
