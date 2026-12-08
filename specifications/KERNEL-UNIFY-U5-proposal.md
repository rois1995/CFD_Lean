# KERNEL-UNIFY U5 · Generic certificate engine

**Decision requested.** Freeze the generic certificate-engine scope on the
accepted U4 baseline `7ccb7068e24ec17fdbfc168e89627104cb70d77f`. Reuse the
shared numerical layers and the accepted arithmetic backends and controls.
The first implementation tranche is the checked dyadic interval backend,
the layer and tableau inclusion laws needed by periodic first-order
Burgers, and a direct-interval adapter qualified on the accepted E1I-B
FE and SSPRK3 controls. Add restart and shadow support in their own
implementation tranches. Each accepted E1 checker migration requires its
scoped pin amendment and independent acceptance.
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
| KU5-A | Certify the dyadic interval arithmetic used by the engine and add a finite-precision dyadic shadow representation with checked enclosure and branch decisions. Reuse existing scalar operations and witness the constants and model operations actually consumed. |
| KU5-L | Compose successful-operation inclusion through component reconstruction and lift, ordered face transfers, residual scatter, volume action, FE and the labelled tableau. Pass the geometry, exterior-state, layout, model and domain premises explicitly. |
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

For the shadow backend, use a configured fixed dyadic grid with spacing
`2^-p`. A point is a signed integer on that grid. Decode each supplied
point exactly. When executing point primitives, round the point value
down to the grid, including at a negative half-grid. Carry a checked
outward enclosure of the corresponding real computation and require
the represented point to lie inside the produced enclosure. Verify
primitive and constant rounding, exact conversion, endpoint and
precision limits, and error propagation. A checker may validate an
externally supplied successor by the defect test without prescribing
how its generator chose that point. The E1W-E study's midpoint generator
is an example of a separate producer.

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

Take corresponding fixed layouts with aligned cell, face and incidence
indices. Relate the cell components, oriented areas, volumes, boundary
values, timestep and coefficients, including the model's real-domain
premises. Preserve index and accumulation order. The enclosure at
each instruction slot must contain the matching real slot whenever
that instruction succeeds. The FE witness consumes the layer
inclusion laws. The blend witness consumes the two indicated earlier
slots and their weights. Prove the result by induction over the
existing labelled tableau evaluator. On failure, return the first
failure label and publish no successful result for that step.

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
| Dyadic inclusion and first direct adapter | Use [`DyadicInterval` and `Eval`](../CFDLean/Exec/E1/IntervalKernel.lean), its successful `collect`, and the [branch audit](../CFDLean/Exec/E1/IntervalLimiter.lean) where needed. Reuse [`Periodic1D`](../CFDLean/Exec/FV/Periodic1D.lean), [shared FV operators](../CFDLean/Exec/FV/Kernel.lean) and [`runTableau`](../CFDLean/Exec/FV/Tableau.lean). Relate the candidate adapter to [`IntervalTrajectory.AdapterSound` and its checker](../CFDLean/Exec/E1/IntervalTrajectory.lean) and the [accepted shared Burgers adapter](../CFDLean/Exec/E1/SharedInterval.lean). The initial spatial witness covers uniform periodic first-order Burgers with positive width, the same state layout and the accepted Rusanov arithmetic profile. Limiter and Euler instances need their applicable audit and model premises before rebinding. |
| Restart | Reuse the [restart checker](../CFDLean/Exec/E1/RestartChecker.lean) and its stage contraction and replay witnesses as the first model binding. Keep the four 1,000-step qualification cases, original negative controls and 60-second checker limit from [E1W-B](../reviews/KERNEL-UNIFY/U3-E1W-B-Acceptance.md). |
| Shadow | Validate a supplied shadow prefix with exact point decoding, checked enclosure, the qualified restart recurrence and an exact observed-word distance. Exercise a small Burgers shadow trace through the already qualified restart witness before adding a new model law. Use the [E1W-E study](../references/E1W-E-study.md) as reference evidence for a later separately frozen Euler certificate. |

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
   exact grid values and on both sides of zero.
3. For the initial direct-interval tranche, replay the frozen E1I-B
   rational oracle, FE/SSPRK3 observations, positive prefixes, rejection
   cases and resource limits on the pinned toolchain. Compare interval
   endpoints, bounds, native words and first failure. Repeat the
   applicable accepted controls for each later rebinding.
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
