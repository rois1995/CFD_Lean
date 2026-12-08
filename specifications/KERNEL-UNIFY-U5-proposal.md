# KERNEL-UNIFY U5 · Generic certificate engine

**Decision requested.** Freeze the generic certificate-engine scope on the
accepted U4 baseline `7ccb7068e24ec17fdbfc168e89627104cb70d77f`. Reuse the
shared numerical layers and the accepted arithmetic backends and controls.
The first implementation tranche is the checked dyadic interval backend,
the generic FV and tableau inclusion laws, and their first instance in
the E1I-B direct-interval adapter for periodic first-order Burgers FE and
SSPRK3. Add restart and shadow support in their own implementation
tranches. The migration table gives each accepted E1 checker a disposition.
Each rebinding requires a scoped pin amendment and independent acceptance.
[U0 engine scope](KERNEL-UNIFY-proposal.md#u5-generic-certificate-engine) ·
[U4 acceptance](../reviews/KERNEL-UNIFY/U4-Acceptance.md) ·
[U5 result map](KERNEL-UNIFY-U5-results.json)

## Principles compliance

- Use the existing mesh and space, model capabilities, component lift,
  oriented transfer, signed residual, volume action, and labelled
  FE/blend interpreter. Put certification in relations, operation witnesses
  and drivers that consume those layers. The exact-real target remains the
  accepted discrete scheme with the specified inputs.
  [Principles §§1–7 and 10](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable)
- Keep the native word replay, backend enclosure and model stability
  obligations explicit. Compare results and the first rejection through
  the accepted entry points and preserve audited order and resource limits.
  [Principles §§11–12 and 14](../roadmap/PRINCIPLES.md#11-exact-real-floating-point-and-optimized-results-are-different-claims)
- Reuse the successful-operation laws of the dyadic interval backend.
  Prove the exact relation used at branch operands, including undecided
  signs, and keep arithmetic precision and fallback policy at the backend
  and certificate boundaries.
  [Principles §§17–18](../roadmap/PRINCIPLES.md#18-arithmetic-precision-belongs-to-the-execution-backend) ·
  [Sequencing §§13–14](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic)

## Claims and hypotheses

| ID | Required result |
| --- | --- |
| KU5-A | Provide dyadic interval and shadow backends through the shared `Scalar` and checked `ScalarSign` capabilities. Witness the constants and operations each method consumes. Run shadow evaluation and local-defect enclosure through the shared FV step and tableau. |
| KU5-L | State backend-relational inclusion once for each generic FV layer and the labelled tableau over the model and mesh views. Apply those witnesses to uniform periodic first-order Burgers in the first tranche. |
| KU5-D | Use a shared transition or composition of FE and blend actions to implement the direct-interval driver. Prove successful prefix inclusion, bound the error to the decoded observed words, and preserve the original first failure in the first E1I-B qualification. |
| KU5-R | Compose a restart driver from a qualified one-step defect, a model-supplied stability bound on the checked domain, and any validated conversion between norms. Prove the prefix recurrence and exercise the accepted E1W-B controls. |
| KU5-S | Certify supplied dyadic shadow successors from enclosed local defects and the restart bound, then bound the binary64 discrepancy in the requested norm. Validate every required binary64 successor word and prefix budget. |
| KU5-P | For every checker migrated, bind the original accepted statement, domains and controls through a scoped pin amendment and independent review of the exact implementation head. |

### Arithmetic and branches

For a successful scalar computation, its relation to a real operand is
containment in its checked interval. Use outward-rounded `Eval p` and
the existing successful collection semantics to transport the real
reference. An error supplies no successful enclosure. Carry explicit
laws for constants, arithmetic and model-supplied operations such as
square root and admissibility. In the first E1I-B adapter, keep its
existing precision, shape and resource validation, binary64 decoding
and interval rounding at the same operation boundaries.

The shadow operand carries a signed integer point on the fixed dyadic
grid of spacing `2^-p` and a checked outward enclosure. The backend
precision `p` is separate from the model and integrator. Provide instances
of [`Scalar`](../CFDLean/Exec/Kernel.lean) and
[`ScalarSign`](../CFDLean/Exec/LimiterKernel.lean) for that type. Use the
checked operand audit at every consumed sign decision before evaluating
the Boolean instance. Decode each supplied point exactly. For point
primitives, use floor toward negative infinity, including
`-2^-(p+1) ↦ -2^-p`, and require the rounded point to lie within the
produced enclosure. Verify primitive and constant rounding, endpoint
and precision limits, exact conversion, and propagation of failures.

The in-repository Burgers shadow producer instantiates the same
[`Periodic1D`](../CFDLean/Exec/FV/Periodic1D.lean) FV step and labelled
[`runTableau`](../CFDLean/Exec/FV/Tableau.lean) with the shadow backend.
The checker evaluates the same step from the supplied center `c` with
the dyadic interval backend to enclose the real one-step image used in
the defect. A separately generated successor enters through the same
exact decode and defect check. The E1W-E midpoint generator is an
example of an external producer.

For each sign-dependent reconstruction, upwind or admissibility
decision, check the enclosure of the actual operand before using the
Boolean decision. Strict positivity succeeds when the lower endpoint
is positive. The nonpositive outcome succeeds when the upper endpoint
is at most zero. Prove agreement with the real decision for every
enclosed operand. Reject uncertain or unsupported decisions at the
stage that first needs them. Use a sound hull for arithmetic `max`
when the profile does not select a branch. Keep any audited branch
selection and fallback under its model and profile's existing rules.

### Layer inclusion and checker contracts

State the inclusion laws over corresponding generic `FV.Model` and
`FV.Mesh` views, a backend relation to the real reference, and aligned
cell, face and incidence indices. In each law, related inputs and
successful execution imply related outputs at the same indices.
Supply the layout and geometry relations for cell components,
oriented areas and volumes, the exterior-state relation, and
operation witnesses for the model, arithmetic and checked decisions.
Include the real-domain premises, positive mass data where used, and
related timestep and tableau coefficients. Preserve index and
accumulation order.

| Layer | Successful-operation witness shape |
| --- | --- |
| Reconstruction and component lift | Related field, stencil geometry, component maps and audited reconstruction imply related traces at each incidence. |
| Transfer | Related oriented area, interior or exterior traces and numerical flux operations imply a related transfer for each face. |
| Residual and scatter | Related face transfers and state arithmetic imply related residuals at corresponding cells, using the same ordered incidences. |
| Volume action and FE | Related residual, cell volume, state, time and timestep, with the volume-division premise, imply related volume-scaled residual and FE state. |
| Labelled tableau | Related initial data and coefficients, and FE/blend witnesses on the referenced earlier slots, imply related values at every successful slot and at the selected output. Prove this by induction over the existing evaluator. A failed stage exposes its first failure and produces no accepted step. |

The first Burgers binding discharges these generic premises for its
uniform periodic mesh, first-order reconstruction, no exterior faces,
positive width and accepted Rusanov arithmetic profile. Subsequent
limiter and Euler bindings supply their own operation, admissibility
and audit witnesses to the same laws. The shape inventory is also
recorded in the result map for implementation review.

- **Direct interval.** Start with exact decodes of finite initial words.
  Transport the full enclosure through each qualified step and validate
  observed native words with the existing replay. On success each prefix
  encloses the same discrete real trajectory. Bound the observed-word
  discrepancy from the resulting enclosure and enforce the claimed
  width and error budgets. Preserve the accepted validation order,
  including the first failing prefix.
- **Restart.** At an accepted prefix, let `x` be the exact state and `c` its
  supplied reference center, with `dOld(x,c) ≤ r` in the previous norm.
  Validate `dStep(x,c) ≤ B * dOld(x,c)` for the step norm, with `B = 1`
  for a fixed norm. Require a witness that the ball of radius `B * r`
  and the stage states needed for the stability bound lie in the qualified
  domain. Combine `dStep(T(x),T(c)) ≤ L * dStep(x,c)` with
  `dStep(T(c),cNext) ≤ δ`, using the successful enclosure of `T(c)`
  and the decoded next center for the defect. Enclose `L * B * r + δ`
  outward for the next radius and check the nonnegative factors. Preserve
  the existing E1W-B step and prefix bounds and its model-supplied guards.
  Each model binding supplies its own qualified stability witness.
- **Shadow.** Use the shadow centers in the defect and stability
  recurrence. At each required prefix, add the certified shadow error in
  the reported norm to the exact distance between the decoded native
  state and the supplied shadow state. Verify any norm conversion, all
  required native words, and the budget at that prefix. An unsupported
  basis, decision or claimed conversion fails at its own check.

## Executable crosswalk and pins

| Tranche | Reuse and scope |
| --- | --- |
| Dyadic inclusion and first direct adapter | Use [`DyadicInterval` and `Eval`](../CFDLean/Exec/E1/IntervalKernel.lean), its successful `collect`, and the [branch audit](../CFDLean/Exec/E1/IntervalLimiter.lean) where needed. Relate the candidate to [`IntervalTrajectory.AdapterSound` and its checker](../CFDLean/Exec/E1/IntervalTrajectory.lean) and instantiate the generic layer laws for the [accepted shared Burgers adapter](../CFDLean/Exec/E1/SharedInterval.lean). |
| Direct-interval limiter | Apply the same laws to the indicators, traces and branch audits of [`SharedIntervalLimiter`](../CFDLean/Exec/E1/SharedIntervalLimiter.lean) with E1I-M's existing domain, FE/SSPRK3 and internal SSPRK2 witness. |
| Restart | Reuse the [restart checker](../CFDLean/Exec/E1/RestartChecker.lean) and its stage contraction and replay witnesses as the first model binding. Keep the four 1,000-step qualification cases, original negative controls and 60-second checker limit from [E1W-B](../reviews/KERNEL-UNIFY/U3-E1W-B-Acceptance.md). |
| Shadow | Exercise a small Burgers trace over the same FE/SSPRK3 engine and qualified E1W-B restart domain. Measure the error in the dx-weighted L¹ norm used by E1W-B, using `B = 1` at fixed mesh and width. Validate the local defect with the interval step at the supplied center and add the native-to-shadow distance. Use the [E1W-E study](../references/E1W-E-study.md) as reference evidence for a later separately frozen Euler certificate. |

The initial proof and control work may be additive. Before replacing any
active checker or modifying a protected dependency, pin the exact accepted
baseline and replacement sources in that family's amendment. Require
whole-result equality where the checker is being rebound, including ordered
observations, bounds, rejection reason and first failing prefix. Keep the
[U3 amendment inventory](KERNEL-UNIFY-proposal.md#u3-pin-amendments), the
[U4 helper successor ledger](KERNEL-UNIFY-U4-helpers-bindings.json), and all
historical source and raw-type checks valid. Audit native call sites of
the retained U4 references at every migration. The existing E1 statements,
domains, budgets and artifact formats govern any replacement.

### Accepted checker migration inventory

| Checker and accepted controls | Engine driver | Tranche | U5 disposition |
| --- | --- | --- | --- |
| [E1 one-step](E1-results.json) | None | Retained exact check | Keep the exact rational one-step comparison and its accepted U3 bridge. An interval driver serves a different certificate. |
| [E1P](E1P-results.json) | None | Retained exact check | Keep `checkPropagation` and the accepted exact FE reference and stability-based propagation. |
| [E1S](E1S-results.json) | None | Retained exact check | Keep `checkTrace`, its rational budgets, and the five accepted native observations and shared SSPRK3 reference. |
| [E1M](E1M-results.json) | None | Retained exact check | Keep the exact rational limiter comparison through the accepted one-step checker and U3 bridge. |
| [E1I-B FE/SSPRK3](E1I-B-results.json) | Direct interval | Dyadic inclusion and first direct adapter | Rebind the accepted shared Burgers checker to the qualified adapter in U5 under its own pin amendment. |
| [E1I-M FE/SSPRK3](E1I-M-results.json) | Direct interval | Direct-interval limiter | Rebind the accepted audited limiter checker in U5 under its own pin amendment. Preserve the internal SSPRK2 witness. |
| [E1E FE/SSPRK3](E1E-results.json) | Direct interval when separately qualified | E1E checker-cost follow-up | Retain the accepted checker and its U3 bindings in U5. Any future rebinding requires the Euler admissibility and audited stage witnesses, the existing cost disposition, and a scoped pin amendment. |
| [E1W-B FE/SSPRK3](E1W-B-results.json) | Restart | Restart | Rebind the accepted shared restart checker in U5 under its own pin amendment with unchanged guards, budgets and timing gate. |

E1E production remains on `checkEuler`. The separate
[E1E SSPRK3 checker-cost item](../reviews/KERNEL-UNIFY/U4-Acceptance.md#open-e1e-ssprk3-cost-item)
owns its same-runner ≤1.2× threshold or independently accepted exception
before any shared default switch. E1T remains the separately scoped
experiment. E1W-E implementation, its model stability law and performance
gate require their own freeze. Mesh dimensions, spatial discretization
and time-method coverage stay within the domains qualified by each
adapter and its witnesses.

## Acceptance checks

1. Freeze this proposal with independent scope review and required CI on
   the exact head. Bind executable definitions and checked statements in
   each implementation tranche. Keep existing accepted raw types, source
   pins, and axiom checks in force.
2. Prove primitive and layer inclusion and every successful labelled
   tableau slot. Exercise zero and nonzero signs, intervals touching and
   crossing zero, unsupported division and square roots, invalid
   layouts and failed late stages. Test fixed-grid shadow rounding at
   exact grid values and on both sides of zero, including the prescribed
   negative half-grid case.
3. For the initial direct-interval tranche, replay the frozen E1I-B
   rational oracle, FE/SSPRK3 observations, positive prefixes, rejection
   cases and resource limits on the pinned toolchain. Compare interval
   endpoints, bounds, native words and first failure. Repeat the
   applicable accepted controls for each later rebinding. Record
   same-runner checker timings against that family's accepted checker
   alongside its existing performance gates.
4. For restart and shadow, validate domain and norm-conversion witnesses,
   local defects, the full propagated radius and the distance from the
   decoded observed state. Include wrong native words, missing or
   altered shadow points, budget overflow and failed domain checks.
   Preserve the accepted E1W-B timing gate and distinguish any new
   shadow measurement from existing checker or study qualification.
5. Record the source, fixture and executable digests and runner context,
   and require independent implementation acceptance on the exact head.
   Qualify additive engine tranches and production pin amendments
   through their applicable Integration, Documentation and trusted
   comparator gates.

U5 acceptance requires successful independent implementation reviews of
the generic interval, restart and shadow tranches, and accepted
E1I-B, E1I-M and E1W-B rebindings at their exact candidate revisions
with the original positive and negative replays. Record evidence that
the retained rows still satisfy their existing source and statement
pins and keep their disposition as listed. The E1E cost follow-up,
E1T and the E1W-E certificate stay under their separate gates.
