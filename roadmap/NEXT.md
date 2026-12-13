# Roadmap: next steps

This file contains work that is actionable or close enough to guide near-term implementation. Long-horizon ideas
belong in `FUTURE.md`; persistent architectural rules belong in `PRINCIPLES.md`.

Status date: 2026-11-30.

## Solver output and analysis

Both native drivers can save versioned runs with conservative snapshots and diagnostic histories.
The [run format](../docs/guides/run-output.md) supports offline SVG plots, temporal sequences, run comparison and 2D VTK export. The same files
feed empirical Euler density-wave and smooth Burgers convergence studies.

## Euler and Burgers executable parity

The four paths are cell-centered Euler and Burgers in `fv1d` and `fv2d`. Use a uniform Cartesian
reference geometry in each dimension for common acceptance. Keep the existing graded, sheared and indexed
routes and their separate evidence. The target matrix uses first order, MUSCL (unlimited, minmod, MC,
superbee, van Leer, van Albada and Barth–Jespersen), and WENO, each with FE, SSPRK2 and SSPRK3.
The limiter options refer to MUSCL. A new dimensional adaptation needs a defined stencil and trace
bounds for that geometry, plus Euler admissibility checks. WENO's stencil and admissibility policy
have their own checks. Verify executable configurations through case files and record the selected
blocks and outcomes.

1. Euler 2D first order uses CFL-controlled Forward Euler on indexed meshes and all three time
   tableaus on the periodic Cartesian reference route. Native cases exercise conservation, the
   selected time tableau and rejection of inadmissible inputs before extending reconstruction.
2. MUSCL and all common limiter choices run on uniform 1D and Cartesian periodic 2D Euler and
   Burgers with each time tableau. The native matrix exercises conservative balance and Euler
   admissibility. Directional face traces have an independent Burgers oracle.
3. WENO uses the existing 1D path and a Cartesian 2D normal JS5 reconstruction with transverse
   CWENO and face quadrature. The native controls cover both models, their time tableaus,
   an independent Burgers transfer calculation and a smooth 2D Euler refinement check.
4. After the capability changes merge, run representative first-order, MUSCL and WENO studies for
   each equation and dimension. Compare at common final times on successively refined grids, separate
   temporal error when measuring spatial order, and report weighted conservation and boundary
   transfers. Use long runs with saved frames for videos, separately from smooth convergence cases.

Finish and integrate each workstream before opening the next one. Use the ordinary integration
profile and request a cumulative independent review of the workstream, covering its related changes
together. Run the larger gate at promotion to main. Pause after this sequence before extending the
existing shadow certificate to bound the exact-real versus binary64 discrepancy on the new paths.
Discuss any entropy-based stability estimate at that point.

## Next multidimensional milestone

The [fixed-mesh 2D scalar linear trace contract](../specifications/MD-linear-reconstruction-proposal.md)
has an [independent freeze](../reviews/LR/Contract_Freeze.md). The [implementation](../references/MD-linear-reconstruction.md)
proves the five exact-real claims and checks the four-cell oracle through the production definitions.
The merged implementation has [independent acceptance](../reviews/LR/Acceptance.md).

The [MD-MESH contract](../specifications/MD-periodic-mesh-proposal.md) has an
[independent freeze](../reviews/MD-MESH/Contract_Freeze.md) for the periodic geometry, indexing and
arithmetic-polymorphic generator. The [implementation](../references/MD-periodic-mesh.md) has
[independent acceptance](../reviews/MD-MESH/Acceptance.md) for G, I and X.
[LR seam amendment 1](../specifications/MD-linear-reconstruction-amendment-1.md) has an
[independent freeze](../reviews/LR/Amendment-1_Contract_Freeze.md). The
[implementation](../references/MD-linear-reconstruction-amendment-1.md) has
[independent acceptance](../reviews/LR/Amendment-1_Acceptance.md).
The [MD-MUSCL contract](../specifications/MD-muscl-proposal.md) and its exact oracle have an
[independent freeze](../reviews/MD-MUSCL/Contract_Freeze.md). The
[exact-real implementation](../references/MD-muscl.md) has
[independent acceptance](../reviews/MD-MUSCL/Acceptance.md). The [MD-MUSCL-X contract](../specifications/MD-muscl-exec-proposal.md)
and stage oracle have an [independent freeze](../reviews/MD-MUSCL-X/Contract_Freeze.md).
The [indexed kernel and real SSP refinement](../references/MD-muscl-exec.md) have
[independent acceptance](../reviews/MD-MUSCL-X/Acceptance.md).

- [x] MD-MUSCL-X is complete. The periodic `fv2d` driver, native regression and
  [empirical study](../reviews/MD-MUSCL-X/Driver_Study.md) have
  [independent driver acceptance](../reviews/MD-MUSCL-X/Driver_Acceptance.md).

Binary64 work on the existing 1D step can proceed independently. Burgers and Euler already use
first order, MUSCL and WENO through `fv1d` on implicit uniform, explicit uniform and graded meshes.
[1D executable regression matrix](https://github.com/rois1995/CFD_Lean/pull/65)

The [a priori binary64 feasibility study](../references/FP-a-priori-feasibility.md) compares floating-point
foundations and proposes an a priori track (FP-1 to FP-3) beside the a posteriori E1P/E1S route. It is a study,
not a contract.
The [FP-1 proposal](../specifications/FP1-binary64-standard-model-proposal.md) (binary64 standard model through FloatLib) has an
[independent freeze](../reviews/FP1/Contract_Freeze.md). The [`fp/` package](../references/FP1-binary64-standard-model.md) proves
FP-1a–FP-1d with controls and the statements-only comparator replay. It has
[independent implementation acceptance](../reviews/FP1/Acceptance.md).

The trusted Burgers statements B0 through E0c have an independent
[scientific assessment](../reviews/Burgers-Implementation/Scientific_Review_2026-11-29.md) (PASS) and
[human/domain-owner scientific approval](../reviews/Burgers-Implementation/Human_Signoff_2026-11-30.md) (granted).
For future entries, name the prerequisite for the specific claim and state which work can proceed independently.
Use the numbered priorities to choose among ready tasks. [Sequencing guide](SEQUENCING.md)

## Completed work package 0 - branch governance and release workflow

The protected integration and release flow is in use. [Integration PR #14](https://github.com/rois1995/CFD_Lean/pull/14) ·
[Release PR #15](https://github.com/rois1995/CFD_Lean/pull/15) · [Sync PR #16](https://github.com/rois1995/CFD_Lean/pull/16)

### Branch flow

```text
feature / milestone branch
        |
        | pull request + ordinary CI
        v
      develop
        |
        | release pull request + full paranoid verification
        v
       main
        |
        v
   version / release tag
```

Branch semantics:

- **feature branches:** experimental or in-progress work;
- **`develop`:** integrated code that builds and passes the ordinary verification stack;
- **`main`:** release/reference-quality state that has passed the full release gate;
- scientific acceptance remains separate from Git branch status: merging to `main` does not by itself make theorem
  statements independently accepted.

### Deliverables

- [x] Create `develop` from `main`.
- [x] Protect both `develop` and `main` against direct pushes, force pushes, and deletion, and require pull requests.
- [x] Require the ordinary CI gate for PRs into `develop`.
- [x] Require the full release and paranoid gate for PRs into `main`.
- [x] Split the original GitHub Actions workflow into ordinary integration CI and release verification. Release
  verification runs `lake comparator --paranoid` for every trusted challenge.
- [x] Run required release checks on every PR into `main`.
- [x] Require an up-to-date PR branch and resolved review conversations before merge.
- [x] Document the hotfix path and the PR that brings `main` back into `develop`.
- [x] Define the release tag convention so a tag identifies an exact `main` commit with its theorem catalog,
  specifications, executable and verification evidence.
- [x] Update `AGENTS.md` and contributor guidance to require PRs for changes to `main` and `develop`.
- [x] Keep CI acceptance and scientific acceptance distinct in documentation and automation.
- [x] Add lightweight Integration CI for navigation-only Markdown changes.
- [x] Add a repository-owner PR-only override for required CI on `develop` and `main`.

### Protection policy

- `develop`: PR required, ordinary CI required, up-to-date branch required, conversations resolved, force pushes
  and deletion disabled.
- `main`: PR required, full release/paranoid verification required, up-to-date branch required, conversations
  resolved, force pushes and deletion disabled; normally only release PRs from `develop` (plus emergency hotfixes)
  should target it.

The owner can explicitly override the CI rules on either branch when merging a PR. [CI override procedure](../CONTRIBUTING.md#owner-override-for-ci)

Do not require signed commits or linear history initially unless a concrete provenance/security requirement justifies
the extra friction. A release merge commit from `develop` to `main` is acceptable and provides a useful release
boundary.

Success criterion: routine development can proceed without direct writes to either long-lived branch, while
`develop` remains continuously integration-green and `main` remains a deliberately promoted, paranoid-checked
release/reference line.

## Repository navigation documentation

Start with the [README](../README.md), [architecture guide](../ARCHITECTURE.md),
[concept map](../docs/CONCEPTS.md), [contributor guide](../CONTRIBUTING.md) and [agent guide](../AGENTS.md).
Use pull requests for repository changes, including documentation.

## Priority 0 - close the review and trust backlog

1. [x] Independently accept the six frozen M5 result groups. [M5 acceptance](../reviews/M5/Acceptance.md).
2. [x] Independently accept the corrected FVN implementation. [FVN acceptance](../reviews/FVN/Acceptance.md).
3. [x] Record final scope-pinned implementation verdicts for the amended 1D reconstruction contracts and FVT.
   Reconstruction/WENO and reconstructed Euler are independently accepted at implementation baseline
   `2a9fd68045d61b387dee853a3077cc56662ff6ea`.
   [Final acceptance](../reviews/FV1D/2026-11-29/Acceptance.md) ·
   [WENO review](../reviews/FV1D/2026-11-29/Reconstruction_WENO_Final_Review.md) ·
   [Euler review](../reviews/FV1D/2026-11-29/Euler_Reconstruction_Final_Review.md).
4. Keep JST1 P1–P8 and MC-N review status stage-specific. The proofs and result maps are implemented; the
   paper approvals, statement reviews and migration waiver have their own scopes.
   [JST specifications and result maps](../specifications/JST1/README.md) · [MC-N contract](../specifications/MC-N.md).

The [two-triangle fixture review](../reviews/FV2D/Two_Triangle_Freeze.md) covers only the pinned oriented-face
control. Comparator results are per challenge, and a proof-checking pass does not supply a scientific verdict.
The binary64 certification and multidimensional higher-order tracks can advance independently of these reviews.

## Deferred work package - generated navigation tooling

Revisit generated navigation after the first Burgers review checkpoint. Use the review to identify which lookups to
automate. Changes to Lean source layout, scripts or CI follow the normal validation workflow.

Deliverables:

1. Add umbrella Lean entry modules for major subsystems where useful (for example `CFDLean/Physics.lean`,
   `CFDLean/Geometry.lean`, `CFDLean/Discrete.lean`, `CFDLean/Schemes.lean`, `CFDLean/Time.lean`,
   `CFDLean/Exec.lean`, plus selected subsystem umbrellas such as Burgers or MedianDual).
2. Generate a module/import dependency index and graph from Lean imports rather than maintaining it by hand.
3. Add a lightweight architecture check that can detect forbidden dependency directions (for example mathematical
   layers importing `Exec`).
4. Generate milestone landing pages that connect contract, implementation modules, trusted statements, comparator,
   theorem count and acceptance status.
5. Add a small theorem/concept search CLI over the existing theorem catalog/result maps (filters such as theorem name,
   layer, milestone, module and status).
6. Prefer existing result maps/catalog metadata as the source of truth; do not manually duplicate milestone metadata
   across hundreds of declarations.
7. Run the ordinary validation stack after these changes: at minimum `lake build`, the repository verifier/fixtures
   affected by the change, and generated-file consistency checks; run broader CI when dependency-enforcement behavior
   changes.

The goal is to locate a concept, its authoritative artifacts, its status and its validation commands from the docs and
generated indexes.

## Priority 1 - shared 1D finite volume for Burgers and Euler

FV1D shares the uniform periodic, cell-centered method between Burgers and Euler. The multidimensional
median-dual M1–M6 milestones retain their own geometry and scope.

1. [x] **Specialize M1 physics to one dimension.** The three conserved quantities are density, x-momentum and
   total energy. The physical flux uses the positive unit face and the existing pressure and admissibility.
   [Euler adapter](../CFDLean/Schemes/Euler/FV1D.lean)
2. [x] **Share the first-order step.** Both models supply their physical flux and a two-state speed to the same
   periodic Rusanov and Forward Euler formulas. The sums of the three Euler quantities follow by projection of
   a single state conservation theorem. [Shared method](../CFDLean/Discrete/Periodic/Rusanov.lean)
3. [x] **Implement the four frozen claims and three-cell control.** [Independent review](../reviews/FV1D/Acceptance.md) accepted all four claims. [Contract](../specifications/FV1D.md) · [Proof map](../references/FV1D.md)
4. [x] **Select one physical model per run.** The [native driver](../CFDLean/Exec/README.md#model-selecting-driver)
   runs Burgers with SSPRK3 or Euler with first-order Forward Euler. CI compares Burgers diagnostics and dumps with
   [recorded legacy output](../benchmarks/fv1d/burgers-uniform.txt) and checks Euler against the density-wave benchmark. The [external review](../reviews/FV1D/Driver_Acceptance.md) accepted the driver.
   Non-uniform Euler positivity, Euler MUSCL and native arithmetic certification have separate scope.
5. **Extend dimension after the 1D comparison.** The periodic Euler density-wave benchmark has been exercised.
   The next geometry task is to exercise oriented face fluxes on a fixed 2D mesh. Its exact-real scope allows it
   to proceed independently of E1. For the 3D median-dual method, use the existing Roe, geometry and boundary results. Any correspondence
   with a cell-centered method needs an explicit statement about the control volumes and transfers being compared.
   [Periodic Euler density-wave reference case](../benchmarks/fv1d/README.md)

### Non-uniform fixed 1D finite volume

**Status.** FVN is implemented: first-order and MUSCL steps on a fixed non-uniform periodic mesh, eight frozen
results, three exact controls and a trusted challenge for the scalar claims. The corrected implementation was
[independently accepted](../reviews/FVN/Acceptance.md). [Contract](../specifications/FV1D-nonuniform.md) · [Proof map](../references/FV1D-nonuniform.md)

Use Burgers to test geometry independently of the Euler model change. Apply the shared first-order step to both
models on this mesh once their uniform-grid specializations are established.

Target components (delivered by FVN; see [What FVN showed](../references/FV1D-nonuniform.md#what-fvn-showed)):

1. [x] Explicit 1D cell geometry: cell measure, centroid, left/right faces and face-to-centroid distances. Delivered
   as widths only: a 1D centroid is the cell midpoint, so the centroid distances follow from the widths.
2. [x] Scalar FV update with cell-dependent volumes rather than one global `dx`.
3. [x] Volume-weighted conservation:
   `sum_i volume_i * u_i`.
4. [x] Geometry-aware MUSCL reconstruction using distance-normalized differences and actual face offsets.
5. [x] Proof that the current uniform formulas are recovered as a specialization.
6. [x] Local CFL / bounds / TVD statements and a clear account of which B1--B3 lemmas remain reusable.
7. [x] Avoid premature replacement of every current `Fin n` API: generalize only what the milestone actually exercises.
   FVN adds new modules only.

Success criterion: the extension should require local geometric generalization, not a rewrite of flux, entropy and time
composition layers.

### Burgers line after FVN: kernels, general driver, retiring `burgers1d`

Burgers stays the line where shared capabilities are built first; Euler follows on merged shared code.

1. **FVNA** — executable array kernels on the non-uniform mesh and their exact-real refinement (first order shared
   by Burgers and Euler; Burgers MUSCL with every limiter and SSPRK2/SSPRK3), with the FVN guarantees transferred to
   the arrays. The [independent implementation review](../reviews/FVNA/Acceptance.md) accepted FVNA.
   [Contract](../specifications/FV1D-nonuniform-array.md) · [Proof map](../references/FV1D-nonuniform-array.md)
2. [x] **General driver** — `lake exe fv1d --model burgers|euler` with every former `burgers1d` capability (first
   order, MUSCL with limiters, SSPRK3, diagnostics, dump) plus a non-uniform mesh option. CI checks that
   `fv1d --model burgers` reproduces the `burgers1d` output on the same input. [Driver acceptance](../reviews/FV1D/Driver_Acceptance.md)
3. [x] **Retire `burgers1d`** — the [driver amendment](../specifications/FV1D-driver-amendment.md) removes the
   standalone target. At that checkpoint CI compared the driver against the recorded legacy output. The external reviewer accepted
   the amendment at `6fbbd2a`. [Retirement acceptance](../reviews/FV1D/Driver_Retirement_Acceptance.md)

4. **FV1D-U** — the [Lean implementation](../references/FV1D-unified.md) of all fourteen claims has
   [independent acceptance](../reviews/FV1D-U/Acceptance.md). The [original freeze](../reviews/FV1D-U/Contract_Freeze.md)
   and the [U-L3 width-alignment amendment](../reviews/FV1D-U/Amendment-1_Freeze.md) govern the claims.
   [PR-U1a](https://github.com/rois1995/CFD_Lean/pull/127) exposes all 96 combinations in `fv1d` through the
   accepted `burgersStep` and `eulerStep` dispatch. It includes the combinations originally planned for PR-U1b.

## Priority 2 - E1 machine arithmetic strategy

- [x] Draft the [E1P L¹ propagation contract](../specifications/E1P-propagation-proposal.md)
  and its independent numerical controls.
- [x] Record the [independent E1P freeze](../reviews/E1P/Contract_Freeze.md).
- [x] Implement [E1P Forward Euler propagation](../references/E1P.md) and replay its controls.
- [x] Record [independent E1P implementation acceptance](../reviews/E1P/Acceptance.md).
- [x] Record the [independent E1S scope freeze](../reviews/E1S/Contract_Freeze.md).
- [x] Implement the [E1S SSPRK3 trajectory certificate](../references/E1S.md) and its structured run evidence.
- [x] Record [independent E1S implementation acceptance](../reviews/E1S/Acceptance.md).
- [x] Record the [independent E1M scope freeze](../reviews/E1M/Contract_Freeze.md).
- [x] Implement the [E1M uniform limiter one-step certificate](../references/E1M.md).
- [x] Record [independent E1M implementation acceptance](../reviews/E1M/Acceptance.md).
- [x] Draft the [E1I-B interval backend and first-order Burgers trajectory proposal](../specifications/E1I-B-interval-proposal.md)
  and its independent numerical controls.
- [x] Record the [independent E1I-B scope freeze](../reviews/E1I-B/Contract_Freeze.md).
- [x] Implement the [E1I-B interval backend and first-order checker](../references/E1I-B.md)
  and replay the compiled controls.
- [x] Record [independent E1I-B implementation acceptance](../reviews/E1I-B/Acceptance.md).
- [x] Draft the [E1I-M uniform Burgers MUSCL trajectory proposal](../specifications/E1I-M-limiter-proposal.md)
  and its independent numerical controls.
- [x] Record the [independent E1I-M scope freeze](../reviews/E1I-M/Contract_Freeze.md).
- [x] Implement the [E1I-M MUSCL trajectory checker and case evidence](../references/E1I-M.md).
- [x] Record [independent E1I-M implementation acceptance](../reviews/E1I-M/Acceptance.md).
- [x] Draft the [E1E first-order Euler trajectory proposal](../specifications/E1E-euler-proposal.md)
  and its independent numerical controls.
- [x] Record the [independent E1E scope freeze](../reviews/E1E/Contract_Freeze.md).
- [x] Implement the [E1E Euler trajectory checker and case evidence](../references/E1E.md).
- [x] Record [independent E1E implementation acceptance](../reviews/E1E/Acceptance.md).
- [x] Record [independent E1W-B implementation acceptance](../reviews/E1W-B/Acceptance.md).
- [ ] Scope E1W-B case-file integration for `fv1d`, including all five SSPRK3 stage-output
  arrays per step. Consider an optional per-cell budget for fine grids.

The [U5 acceptance record](../reviews/KERNEL-UNIFY/U5-Acceptance.md)
consolidates the three checker rebindings and the generic interval,
restart and Burgers shadow qualifications. Track retained-reference
call-site and structural checks as follow-ups. The
[E1E shared checker acceptance](../reviews/KERNEL-UNIFY/E1E-Shared-Checker-Acceptance.md)
closes the SSPRK3 cost item. The
[Euler 2D study](../reviews/KERNEL-UNIFY/Euler2D-Materialization-Study.md)
records the measured materialization gain on the indexed route.
E1T and the E1W-E certificate keep their separate gates. The v0.2.0
release requires the owner's explicit approval and release CI.

The Burgers array kernels already use `Scalar α`, with `ScalarSign α` where a limiter needs a sign test. The current
refinement theorems cover the kernel interpreted over `ℝ`. The native driver selects Lean `Float` (binary64). E1 starts
with a design proposal defining an arithmetic backend and its refinement contract. Backend implementations follow
when the contract or a concrete use case justifies them. [Kernel](../CFDLean/Exec/Kernel.lean) ·
[Limiter kernel](../CFDLean/Exec/LimiterKernel.lean) · [Driver](../FVMain.lean)

| Capability | Scope for E1 |
|---|---|
| Kernel arithmetic (`Scalar`) | Minimal operations and constants used to advance the state, including `abs` and `max` for the Burgers flux. `ScalarSign` supplies the sign test for limiters that need it. |
| Runtime arithmetic (illustrative `RuntimeScalar`) | Parsing, formatting, conversions such as `Nat` to the backend scalar, and finite/NaN checks. Keep initialization, I/O and diagnostic reporting at the driver boundary. |
| Optional math | Operations such as `sqrt`, `sin`/`cos` and `exp`/`log`, required only by the component using them. The current driver uses `Float.sin` and `Float.acos` to initialize its sinusoid and `Float.abs` in its scaling and formatting. |
| Arithmetic certification | Relate backend values and operations to `ℝ`. State the domain, arithmetic and runtime assumptions, and the error bound or enclosure that a step or run would certify. |

The capability names illustrate design roles. Introduce an interface only when a concrete consumer needs one.

Lean v4.36.0 defines `Float` and `Float32` as wrappers around the bit-pattern models `Float.Model` (binary64) and
`Float32.Model` (binary32). Basic operations such as addition and division have logical definitions through those models
and native implementations at runtime. Driver functions such as `Float.sin` and `Float.acos` are opaque in the logic.
E1 should inventory the operations it relies on, use model definitions where applicable, and state the assumptions
linking the selected native operations to the model. A solver-level relation to `ℝ` is a separate proof obligation.
[Toolchain pin](../lean-toolchain) ·
[Pinned `Float` source](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/Init/Data/Float/Float.lean) ·
[Pinned `Float32` source](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/Init/Data/Float/Float32.lean)

Compare using the Lean models, a separate IEEE model or external verified arithmetic, and interval enclosures for a
reference run. The future backend family may include binary32, binary64, wider IEEE formats, arbitrary or
multiprecision arithmetic, interval arithmetic, and mixed precision with explicit conversions. Deterministic reference
arithmetic may use reproducible or exact accumulators for selected reductions.

## Priority 3 - verified-run provenance and basic solver output

These are low-risk executable features that prepare the solver for reference simulations without changing numerical
mathematics.

1. Add step- or time-based solution snapshots, not only final `--dump`.
2. Define a machine-readable run manifest containing at least commit, scheme, parameters, arithmetic mode and input
   hashes.
3. Keep diagnostics separate from solution-field output.
4. Plan checkpoint/restart metadata so a restarted run can retain provenance.
5. Done: user-defined case files. JSON cases with expressions, mesh grading, sampling, γ and an optional exact
   solution run with `fv1d --case` ([guide](../docs/guides/case-files.md)). What follows:
   - legacy CLI retirement is done ([independent acceptance](../reviews/FV1D/Legacy_CLI_Retirement_Acceptance.md));
   - PR-T: separate the [planning CFL and stage stop threshold](../docs/guides/time-integrator.md#stage-stop-threshold),
   - PR-C delivers [case-file convergence studies](../docs/guides/run-output.md#convergence-study-of-your-own-case).
   - fv1d case-file only: done. [Driver amendment 3](../specifications/FV1D-driver-amendment-3.md) ·
     [Independent acceptance](../reviews/FV1D/Case_Only_Acceptance.md)
   - PR-D, periodic 2D case files: done. [Driver amendment](../specifications/MD-muscl-exec-driver-amendment-1.md) ·
     [Independent acceptance](../reviews/MD-MUSCL-X/Driver_Amendment_1_Acceptance.md)
   - Fixed-mesh 2D case files migrate triangles and patch under
     [fixed-mesh driver amendment 1](../specifications/MD-fixed-mesh-driver-amendment-1.md), pending independent acceptance.
     A separate amendment can add SU2 mesh files after acceptance.
   - [MD-BURGERS-2D](https://github.com/rois1995/CFD_Lean/pull/142) implements the
     [frozen scope](../reviews/MD-BURGERS-2D/Contract_Freeze.md) on the 2D case interface.
     [Proof and replay map](../references/MD-burgers-2d.md) ·
     [Independent implementation acceptance](../reviews/MD-BURGERS-2D/Implementation_Acceptance.md).
   - Follow up with **MD-BURGERS-2D-M** before 2D binary64 certification. Freeze and prove a first-order
     maximum principle, monotonicity and L¹ contraction under an explicit, provable 2D CFL condition.
     [FP feasibility study](../references/FP-a-priori-feasibility.md#45-2d-burgers-first-order-rusanov-on-the-refinable-periodic-mesh--conditional-estimate)

The driver itself can remain outside the strongest proof boundary initially; the format should nevertheless be
designed so later certification can attach to it.

## Priority 4 - remaining mathematical Burgers extensions

Candidates, to be proposed/frozen separately:

- fully discrete entropy inequality;
- sharper CFL bounds for B1 and B3;
- accuracy/order statements;
- eventual convergence statements;
- adapter between the periodic scalar operator and `CFDLean.Num.antisymmetric_pairFlux`;
- B5 paper correspondence once the reference sources are chosen.

## Priority 5 - M6 composition

Keep M6 on the median-dual track. When proposing it, reconcile the one-step composition in the
[original milestone table](../specifications/M2-proposal.md) with the assembled step already supplied by
[M5](../references/M5.md), and specify any multi-step claim and its admissibility hypotheses separately.

Keep the generic time-evolution interfaces compatible with future variable-step and implicit methods.

## Priority 6 - numerical-core and paper housekeeping

- Narrow `CFDLean.Num.Basic`'s broad `import Mathlib` where practical.
- Move remaining generic JST results (P1-5.4b, P1-5.8) into the numerical core when justified.
- Add the archive pointer note in JST_Paper_Lean.
- Paper 1: all planned statements proved (JST1 P1-P8, 121 of 121): non-affine mixed cells (P7), the Kuhn-split
  counterexample and the interior-vertex failure in a multi-cell mesh (P8), simplex integration (P6). Paper gaps
  G1-G8 are fixed in the paper (2026-11-27); two cosmetic P6 notes and one count ("56" for 96 sub-tetrahedra)
  remain for the paper session.
- Keep the theorem catalog and raw-type evidence synchronized with every milestone.

## Eight-step review queue after PR #50

Read the draft changes bottom-up. Stacking orders their diffs for review. The dependency column gives the
mathematical order. Each proposed contract needs its own independent decision before its downstream work is
accepted. [E1 scope](../specifications/E1-burgers-step-proposal.md)

| Step | Reviewable output | Depends on |
|---|---|---|
| 1 | E1 proposal for a per-cell binary64 error budget on one uniform Burgers step | Existing kernel and E0 real refinement |
| 2 | Exact interpretation of a finite binary64 value, including zeros and subnormals | Pinned Lean binary64 model |
| 3 | Rational execution of the existing stencil and its correspondence with the real kernel | E0 and exact rational arithmetic |
| 4 | Fail-closed step checker and a per-cell soundness statement | 2 and 3 |
| 5 | Native replay with exact, rounded, underflow and rejected cases | 4 |
| 6 | Uniform 1D Euler MUSCL proposal specifying face variables and admissibility | Existing Euler pressure and first-order model |
| 7 | Candidate admissible face reconstruction and exact controls, including a bad raw trace | 6 |
| 8 | Fixed-mesh 2D proposal and exact oriented-face balance control | Existing 1D comparison and a concrete mesh |

Steps 6 and 8 can be reviewed independently of E1. Step 7 covers face values. Positive cell averages after a full
Euler update and a multidimensional gradient reconstruction each require additional hypotheses.

## Step 9 — a second 1D reconstruction family

**Decision for the uniform-grid draft.** WENO-JS5 supplies the second scalar reconstruction family and defines
left and right face values from cell averages. This work can proceed alongside first-order E1, the Euler MUSCL
face-admissibility work and the first-order 2D control. [Higher-order methods](FUTURE.md#9-higher-order-spatial-methods) ·
[FVN layering decision](../references/FV1D-nonuniform.md#layering)

For the selected method, supply a constant case and a nonconstant periodic case with independently computed face
values that distinguish it from MUSCL. Use the two implementations to define the shared operation. At the oriented
face from cell `i` to its successor, return the trace from `i` followed by the trace from its successor. Each method
chooses its stencil and uses the geometry it needs. Compute one numerical flux from that pair and pass it to the
existing finite-volume update.

Before adopting the interface, show that the MUSCL instance reproduces the accepted face values, that both
instances preserve constants, and that both feed the existing conservation theorem. Limiter bounds, Euler
admissibility and machine-error estimates belong to the methods and arithmetic for which they are proved.

The implementation draft selects scalar Jiang–Shu WENO5 on a uniform periodic mesh. It uses a caller-supplied
positive regularization parameter and tests both face owners against exact rational values.
[WENO module](../CFDLean/Discrete/Periodic/Weno.lean) · [Shared interface](../CFDLean/Discrete/Periodic/Reconstruction.lean)

## Reconstruction and executable work after PR #60

At the start of this completed sequence, the driver accepted `--widths` for first-order Burgers, Burgers MUSCL
and first-order Euler. PR #60 supplied the uniform WENO reference. The original dependencies are recorded below.
[Driver acceptance](../reviews/FV1D/Driver_Acceptance.md) · [Executable regressions](../scripts/test_fv1d.py)

The independent review accepted this sequence at `4a44b61833344832a433daa8852558390dee2df0`.
Before production acceptance, freeze the uniform WENO stencil, the graded cell-average candidates
and ideal weights, and the Euler variable, weight and fallback choices at an independently reviewed
proposal revision. The implementation review then checks the bindings and controls against those
choices. [Scientific scope proposal](https://github.com/rois1995/CFD_Lean/pull/66)

1. **Extend scalar WENO to non-uniform grids.** Reconstruct from cell averages over the actual cell intervals.
   Derive the three candidate polynomials, ideal weights and smoothness indicators for each oriented face stencil.
   State the width and regularization hypotheses needed for well-defined weights. Show reduction to the uniform
   WENO-JS5 reference at equal widths, constant preservation and local quadratic exactness. Check both
   traces against independently computed values at a periodic seam with unequal widths.
2. **Route WENO through Burgers and `fv1d --model burgers`.** Feed reconstructed states to the existing Rusanov
   flux at every SSPRK3 stage. The uniform route can start from #60. The explicit-width route depends on step 1.
   Connect the arithmetic-polymorphic array kernel to the exact-real step, then compare native dumps and
   width-weighted mass. Retain the frozen first-order and MUSCL transcript, limiter behavior and diagnostics.
3. **Route MUSCL and WENO through Euler and `fv1d --model euler`.** Specify which Euler variables each method
   reconstructs and how it supplies positive density and pressure at both sides of each Rusanov face. Start
   MUSCL from the [Euler trace proposal](../specifications/FV1D-euler-traces-proposal.md). For WENO, specify
   the system weights and admissibility fallback. Uniform Euler can proceed alongside step 2. Graded-grid
   MUSCL needs its width-aware slopes and admissibility checks, and graded-grid WENO also needs step 1.
   Replay the periodic density wave from [PR #32](https://github.com/rois1995/CFD_Lean/pull/32) and check
   mass, momentum and energy. A positivity theorem for updated cell means remains a separate milestone.
4. **Verify the executable on both mesh paths in GitHub CI.** For each model and each of first order, MUSCL
   and WENO, invoke the public executable on an implicit uniform mesh, the same mesh supplied via `--widths`,
   and a genuinely graded periodic mesh. Check uniform parity, face orientation at the seam, dumps and
   width-weighted conservation against independent references. Exercise invalid widths at the driver boundary.
   Add cases as each route lands. Completing the full matrix requires both model integrations.

This is the requested scheduling order. Neither floating-point certification nor the fixed-mesh 2D control
is a prerequisite for these four steps. Numerical regression tolerances and backend-specific error theorems
are separate review claims.

The four steps above landed in PRs #62–#65. The [reviewer guide](../reviews/FV1D/Overnight/Reviewer_Prompt.md#four-implementations-after-the-reconstruction-roadmap)
records how each layer was checked.
