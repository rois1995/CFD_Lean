# Roadmap: long-lived design principles

These are the architectural objectives that should survive individual milestones. They are not a promise that every
feature exists today. Changing one of these principles should be an explicit design decision, not an incidental
consequence of implementing a new scheme.

## Block composition and conflicts

This rule governs all milestones, including work outside a milestone. Extend the shared path through
explicit capabilities and contracts. Keep physics, geometry, reconstruction, limiting, boundary data,
numerical transfer, assembly, time evolution, arithmetic and verification independently replaceable
where their hypotheses hold. Apply the rule to executable paths, mathematical specifications and proofs.

Before changing behavior, identify the block that owns the change, its inputs, outputs and assumptions,
the existing callers to preserve, and how to check both reuse and rejection of incompatible combinations.
If a shared path lacks a capability, extend it first. Keep scheme-specific mathematics in its own block.
A different valid formula, backend adapter or independent reference check can be necessary. Duplicating
a solver or a proof chain for each combination defeats the design.

For example, a physical boundary may supply an exterior state to a compatible numerical flux or prescribe
a transfer directly. A new reconstruction may need a boundary stencil. Neither change warrants copying
the face loop. Test a compatible substitution while holding the other blocks fixed. Reject unsupported
combinations explicitly. Preserve existing arithmetic order, accepted statements and evidence.

### Coverage before freeze

The unit of design is a capability and every compatible consumer, in both directions. A new boundary
must reach existing compatible fluxes. A new flux must reach existing compatible boundaries. Apply the
same rule across reconstructions, limiters, meshes, integrators, backends, drivers, proofs and replay.
Inspect both the current base and changes planned together. Include paths excluded by today's parser
when their mathematical contracts fit. A missing adapter, test or proof is work to schedule.

1. The proposal author derives an inventory from the contracts, registered instances and real dispatch
   paths, including callers outside the requested example. Cite the base revision, sources and a
   reproducible query or enumeration. Include joint constraints. Pairwise compatibility alone cannot
   prove a whole configuration valid. Group interchangeable instances only with an explicit argument
   covering the entire group and a test enumerating its members.
2. For each compatible configuration, bind the shared implementation, evidence for each claimed guarantee,
   positive execution and negative control to the proposal. Plan missing adapters and proofs in scope.
   Exclude a configuration only for a specific violated precondition with an explicit refusal check.
   Time pressure, a missing implementation or a benchmark limited to Rusanov are not incompatibilities.
3. Before freeze, the reviewer independently derives the inventory and compares both sets. Record
   discrepancies and the resolved matrix in the review. Withhold freeze for a missing consumer,
   unjustified exclusion or implementation that specializes a generic path to one example.
4. Before merge, compare the frozen set to the candidate's actual capabilities and executed evidence.
   Test that changing only a compatible block reaches its real implementation. Reject silent substitution.
   A newly discovered consumer requires an amendment before acceptance. A staged delivery must keep
   every open row visible and cannot claim full coverage or close the milestone with a compatible row missing.

For example, F8's first-order Rusanov driver establishes that specific route. To generalize it, inspect
the physical boundary policies separately from interior fluxes, limiter stencils and verification paths.
A scalar-only HLL implementation does not prove Euler compatibility. A parser whitelist alone does not
prove incompatibility. If the assignment forces partial coverage, follow the stop procedure below.

### CI cost and coverage

Cover every applicable obligation. A configuration ID does not imply a separate simulation, job or
workflow. Extend the existing checks first. Apply this rule to changes in selectors, proofs, tooling,
workflows and release checks, even when the new implementation adds no workflow file.

**Before freeze.** Pair the independent block inventory with an evidence map. For each ID and claim
identify the responsible layer, assumptions, test or theorem, concrete executable binding, negative
control, earliest required stage and dependencies that invalidate the evidence. A generic theorem may
cover multiple instances only after checking its hypotheses for each. A shared implementation may
justify grouping when the reviewed equivalence covers the claimed property. Retain checks of dispatch,
parameters, boundaries, arithmetic and refusal behavior wherever they differ. Sampling alone cannot
discharge a universal claim. Keep any explicitly required exhaustive campaign until its contract changes.

**Bound the claim.** Follow the specification through its domain, hypotheses, algorithm, selected
implementation, installed digest, rounding and actual result. Record open premises even when an
external estimate appears conservative. A theorem conditional on a local bound cannot certify
an externally computed bound without an inclusion proof. Check this distinction with unequal
spatial and temporal increments in the P2 mixed derivative example. Keep the general theorem,
verification of one output and empirical observations separate. A declaration check cannot
prove a formula. Execute the controls for every remaining gap.

**Plan the smallest sufficient run.** Count jobs after matrix expansion across all triggered workflows,
including build, retry allowance, replay, independent audit and aggregation. Separately estimate solver
invocations, total runner-minutes, elapsed time, peak memory and artifact bytes. Compare against a
pinned run or a bounded pilot on comparable runners. Show the marginal cost of adding one more
instance. Justify every new axis by a distinct failure it detects. For example, adding a flux requires
checking compatible consumers, not multiplying every historical mesh refinement by the new flux.

| Decision point | Default placement, subject to existing required checks |
|---|---|
| Push | Validate the plan, changed contracts, fast refusal and dispatch checks. Cancel superseded work only where safe. |
| Component PR | Exercise the changed block and affected consumers, including interactions that can break composition. |
| Cumulative candidate | Reconcile the entire inventory with proofs, installed evidence and required regressions on the reviewed candidate. Include independent verification. |
| Release | Verify the actual packaged binaries, migration, provenance and release-specific campaigns. Never postpone a merge requirement to release. |

A schedule may provide extra exploration. Its success cannot replace evidence required on a specific
candidate. Count a push to a component PR under the component event, including all workflows it starts.
For stacked PRs also report the combined cost of simultaneous events, with any duplicate work identified.

**Before dispatch.** For new or expanded matrices derive the job and execution counts from the actual
plan before launching heavy work. Compare them and estimated runner-minutes with the reviewed limits.
Add a cheap check in an existing planning step and a negative test for excess expansion. Bound batches
by measured runtime, memory and artifact limits. Group short checks and reuse one build per identical
target when safe. Keep independent audit separate from production of evidence. On missing inputs,
unknown cost or excess, stop the expansion and report it. Use a bounded pilot or a reviewed amendment.
Never truncate a matrix, grant a success on timeout or drop scientific thresholds to meet a budget.

**Bind production to consumption.** Share one verified build within an installed workflow.
Start each case with a fresh installation and preserve the ID, outcome and receipt. Failure of
one case fails its batch. An interrupted or absent case remains incomplete. Independent audits
reconcile the whole inventory before acceptance. The installed planner grants no cross-run
scientific credit. Any future extension must meet the following conditions.

**Reuse across runs.** Treat a cache hit as an optimization only. Reuse an accepted result only when
the contract permits it and the consumer verifies trusted provenance, source tree, executable digest,
toolchain, platform, arithmetic, input, verifier, workflow and scope. Check the base, head and merge
identity whenever relevant. A matching head alone is insufficient. Re-run affected checks on mismatches,
missing artifacts or uncertain dependencies. Preserve independent review and required PR statuses.

**Before acceptance.** Publish measured totals versus plan, including retries, waiting time and reasons
for skipped or reused work. Compare expected IDs from source against the evidence map. Reject missing,
stale or conflicting evidence. Report an overrun and obtain independent review of a revised plan before
repeating it. A cost exception cannot waive a scientific obligation. Use the stop procedure for any
request to weaken coverage.

### Stop and report

If the requested approach conflicts with this rule, or compliance becomes uncertain for a concrete reason,
pause the affected work before implementing or approving the deviation. Report to the owner, even when
the instruction came from the owner or an approved plan. Use this short format.

- **Request** — identify the instruction and the affected files or contracts.
- **Conflict** — explain which shared layer would be copied, bypassed or coupled and the impact on users or proofs.
- **Alternative** — propose the smallest composable change and a discriminating check.
- **Decision** — state what is paused and what decision is needed. If a change already exists, preserve the diff for review.

Resume only after the owner explicitly resolves the conflict. A proposed change to this principle needs a
documented architectural decision and independent review before implementation. Amend affected frozen
contracts through the existing process. Blanket approval, an earlier exception, silence or a successful
build grants no exception. Ordinary compatible work proceeds under the standing authorization.

## 1. The trusted object is the formal statement and checked proof

The intended trust chain is:

```text
scientific source / modelling decision
        ->
reviewed formal statement
        ->
Lean proof
        ->
kernel / comparator checking
        ->
executable refinement
        ->
run provenance
```

Agents, generated code, numerical experiments and external implementations can propose evidence, but they are not the
source of mathematical truth.

## 2. Separate PDE semantics, discretization, execution and machine arithmetic

Do not prove CFD mathematics directly against CUDA, MPI, mutable arrays or a compiler backend.

Keep explicit refinement layers:

```text
physical model
  -> mathematical discretization
  -> executable algorithm
  -> machine arithmetic
  -> optimized / parallel backend
```

Each arrow should have its own specification and proof obligations.

## 3. Be discretization-agnostic at the right level

The library should support different realizations of the same numerical ideas without pretending that their geometry
is identical.

Examples already present are:

- cell-centered periodic finite volume for the scalar Burgers line;
- node-centered median-dual control volumes for the Euler line.

Flux consistency, conservation, entropy concepts and time composition should be shared where mathematically natural.
Reconstruction, geometry, boundary assembly and other method-specific operators should remain specialized.

## 4. Keep mesh and field conceptually distinct

New generic APIs should not require one global `dx`, an eternally fixed index set, or immutable geometry.

The architecture should remain compatible with a future dependent state such as

```text
(mesh, values : mesh.Dof -> U)
```

even while simple milestones continue to use `Fin n -> U`.

This is required for non-uniform grids, ALE motion, remeshing and AMR.

## 5. Geometry is data with explicit validity assumptions

Numerical theorems should state the geometric hypotheses they need: positive volumes, valid orientation, conforming
connectivity, admissible face measures, and so on.

Mesh-quality heuristics need not all be formally optimal, but invalid geometry must never be silently accepted as if
it satisfied a theorem's hypotheses.

## 6. Physical boundary conditions and discrete boundary realizations are different layers

A physical boundary condition should have method-independent semantics where possible. Its numerical realization may
be different for:

- cell-centered FV (exterior / ghost states and face fluxes);
- node-centered dual FV (boundary patches / transfers);
- FEM or DG (weak boundary terms).

Prove that each discrete realization implements the intended physical condition rather than forcing one universal
discrete BC mechanism.

## 7. Certificates should remain composable

Prefer separate properties such as:

- consistency;
- conservation;
- monotonicity;
- Lipschitz bounds;
- TVD / invariant-region preservation;
- entropy stability;
- positivity / admissibility;
- constant-state preservation;
- geometric conservation;
- conservative remapping.

Avoid monolithic scheme structures that make reuse or replacement of one component unnecessarily difficult.

## 8. Conservation and admissibility are first-class global invariants

For realistic systems, the framework should make it possible to track appropriate invariants across:

- spatial discretization;
- time integration;
- boundary conditions;
- mesh motion;
- remapping;
- checkpoint / restart;
- parallel execution.

For compressible flow, positivity of density and pressure and preservation of the admissible state set should become
first-class proof obligations where the chosen method supports them.

## 9. Reconstruction and gradients are geometry-aware components

Do not hard-code uniform-grid formulas such as `+/- slope/2` into the generic reconstruction concept.

Uniform MUSCL should be a specialization of a geometry-aware reconstruction. Higher-dimensional gradient
reconstruction and viscous operators should fit the same component/certificate philosophy.

## 10. Time evolution is more general than one fixed explicit step

Generic APIs should leave room for:

- variable time steps and CFL policies;
- SSP methods;
- implicit and IMEX methods;
- pseudo-time / steady iterations;
- nonlinear and linear solver tolerances;
- residual-based stopping criteria.

The current explicit schemes are concrete realizations, not the universal definition of time evolution.

## 11. Exact-real, floating-point and optimized results are different claims

Keep these claims separate:

```text
exact mathematical theorem
exact-algorithm refinement
floating-point error / enclosure
parallel or optimized implementation refinement
```

A `Float` run must not inherit exact-real guarantees without a proved machine-arithmetic bridge.

## 12. Maintain a strong reference mode even if faster modes are added

A future solver may deliberately offer two styles:

- a deterministic reference mode with the strongest reproducibility and proof coverage;
- performance modes using GPU/MPI, fused kernels and less constrained reduction order, with appropriate bounded-error
  or refinement guarantees.

The reference implementation can be valuable as a formally grounded comparator even if it is not the fastest CFD
code.

## 13. Parallelism and repartitioning live below numerical semantics

Domain decomposition, ownership, halos, overlap schedules, GPU thread mappings and MPI repartitioning should refine
the same global mathematical operator.

A repartition changes ownership, not the mathematical mesh. AMR/remeshing changes the approximation space and
therefore requires a numerical transfer operator. Do not conflate the two.

## 14. A formally meaningful run needs provenance

The long-term output of the project is not just an array of numbers. A reference run should be able to identify:

- repository commit and formal specification version;
- mesh and initial/boundary data hashes;
- physical model;
- reconstruction / flux / time integrator;
- timestep policy;
- arithmetic and execution backend;
- applicable theorem/certificate set;
- deterministic/reproducibility settings.

A machine-readable run/guarantee manifest should eventually travel with output data.

## 15. Distinguish implementation, discretization and modelling error

The long-term verification story should keep separate:

- implementation/refinement error;
- machine-rounding error;
- discretization error;
- modelling error.

Proving that code implements a scheme is not by itself a convergence or physical-validity theorem.

## 16. Stress-test abstractions with concrete milestones

Do not generalize merely because a future feature can be imagined. Introduce abstractions when a concrete milestone
needs them, while ensuring current APIs do not unnecessarily rule out known future requirements.

Exercise model and geometry changes independently. Use Burgers and Euler on the same uniform periodic 1D method
to test the model interface, and use a non-uniform fixed 1D mesh to test geometry.


## 17. New equation systems enter through capabilities, not solver clones

Adding a new PDE family should primarily extend the physical-model layer with the capabilities that actually exist for
that model, for example:

- state and admissibility;
- convective flux;
- entropy structure;
- wave-speed or spectral information;
- diffusive / viscous constitutive laws;
- source terms;
- constraints.

Generic numerical components should depend only on the capabilities they need. Burgers, Euler, Navier-Stokes,
multispecies flow and future systems should reuse common discretization/time/execution machinery where the mathematics
is genuinely shared.

Do not force every PDE into one universal conservation-law interface. Constrained systems such as incompressible flow
may require a different solver structure while still reusing geometry, gradients, time integration, linear solvers and
execution refinement.

Use one generic numerical kernel per dimension for all models on the same method. Reuse shared layers across
dimensions and supply geometry through a view for each mesh. The earlier periodic 2D advection path bundled the
flux with reconstruction, and Burgers repeated transfer and update wiring. That duplication motivated extracting
the shared layers. Add a model through its capabilities, and add a dimension through a geometry view and any
shared operations its discretization requires. [Shared finite-volume extension points](../ARCHITECTURE.md#extending-the-shared-finite-volume-kernel)

## 18. Arithmetic precision belongs to the execution backend

Keep generic `Physics`, `Geometry`, `Discrete`, `Schemes`, `Entropy`, and `Time` mathematics independent of machine
types such as `Float` and `Float32`. Preserve arithmetic polymorphism in executable kernels where practical. Select
precision in execution and refinement layers. If the algorithm itself depends on a representation, state that
dependence explicitly in its specification.

Keep the path to a certified run explicit.

```text
mathematical scheme over ℝ
  -> generic numerical kernel with exact-real refinement
  -> selected arithmetic backend
  -> backend-specific refinement or error certificate
  -> certified run under the certificate's hypotheses
```

The kernel interpreted over `ℝ`, binary32 and binary64 implementations, arbitrary precision, interval enclosures,
and mixed precision are distinct realizations with distinct proof obligations. Extending an exact-real guarantee to
a machine run requires a theorem relating the selected backend to the exact algorithm under stated hypotheses.
An optimized or parallel implementation has its own refinement obligations, including any change in reduction order.
