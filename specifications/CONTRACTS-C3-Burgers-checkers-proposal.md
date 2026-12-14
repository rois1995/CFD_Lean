# C3 · Migrate the first-order Burgers checkers to shared FV

The second C3 retirement group covers the rational single-step checker, the
fixed-step propagation checker and the SSPRK3 trace checker for uniform
periodic first-order Burgers. The functional archive is the
[reviewed C3 inventory baseline](https://github.com/rois1995/CFD_Lean/tree/443ac2714e60dd429c91709a23d1754fec04d539)
on `develop`. The [result map](CONTRACTS-C3-Burgers-checkers-archive-bindings.json)
pins the relevant source, toolchain, accepted statement types and replay inputs.

## Principles compliance

Apply [principles 2, 9, 11, 12 and 18](../roadmap/PRINCIPLES.md). Reuse the
shared FV evaluator, tableau and checker arithmetic. Keep the historical
artifacts reproducible and preserve the arithmetic order of the native path.

## Shared evaluator and crosswalk

Use `FV1D.Compatibility.uniformBurgersFirstOrder` for the native and rational
Forward Euler steps. The existing `eulerStepArray_eqGeneric` proves equality
with `eulerStepArray` for every array, width and timestep in the shared scalar
model. Use its instances for `Float`, `ℚ` and `ℝ`. At the intermediate revision
where both names exist, prove the following equalities on the whole results.

| Operation | Exact comparison |
| --- | --- |
| `E1.checkStep` | Boolean equality for every input and budget, including failed decoding and invalid budgets. Keep the independent rational comparison and the original size, width, time and budget guards. |
| `E1.Propagation.stepOK` and `E1.checkPropagation` | Equality of the word-binding Boolean and the whole optional list of exact prefix bounds. Preserve the rejected trace shapes and the zero prefix. |
| `E1.SSPRK3.observe` | Equality of the complete structure, including the three FE outputs, two blends, timestep and budgets. Preserve the existing coefficient words and operation order. |
| `E1.SSPRK3.stepOK` and `E1.SSPRK3.checkTrace` | Equality of the Boolean and the whole optional list of exact prefix bounds, including failure of any stage, shape, word or budget guard. |

Factor the checker logic only where necessary to compare its two evaluators.
Use the `sharedCheckStep_eq`, `sharedPropagationStepOK_eq`,
`sharedCheckPropagation_eq`, the existing `observeShared_eq`, `sharedSSPRK3StepOK_eq`
and `sharedCheckTrace_eq` theorem names listed in the result map. Pin the
intermediate revision by full commit SHA before acceptance.

The comparison bindings use [the merge of the crosswalk #272](https://github.com/rois1995/CFD_Lean/tree/464754f682c4c2929496ec954adfa60fb3df1b7b),
where both evaluators are still present. The result map pins the raw Lean types
from that revision and treats Forward Euler plus propagation separately from
SSPRK3. The active soundness and refinement declarations have their own
entries. The later identity proofs over the shared implementation do not serve
as evidence of the original comparison.

The Forward Euler and propagation native replay artifacts of
[#279](https://github.com/rois1995/CFD_Lean/actions/runs/48674252982)
come from a checkout whose tree equals the integrated tree. They support
that integration. The paired archive replay and the SSPRK3 runtime gates
remain separate acceptance requirements.

Both intermediate paths use the same decoder, comparison, guards and prefix
arithmetic. The live path retains only the shared evaluator. The existing
entry points keep their names, inputs and result meanings during the migration.

## Active proofs and retirement

Prove the live cast and per-cell results directly for the shared step. Preserve
the original norm, CFL, finiteness, initial data, domain and prefix hypotheses
in the propagation and SSPRK3 soundness results. The historical statements
whose types name the old numerical body require an explicit catalog disposition
before that body can leave the active package. The result map lists the first
affected theorem pins. Extend it to every affected consumer using the Lean
inventory before changing any existing binding.

Include the legacy refinement `eulerStepArray_refines`, the crosswalk
`eulerStepArray_eqGeneric` and the direct successor
`uniformBurgersFirstOrder_refines`. Check the benchmark exports under
`benchmarks/ReviewCases/E1/`, the signed E1/E1P/E1S and U3 result maps,
`FVMain` and the audit in `benchmarks/ReviewCases/C3FVDependencyClosure.lean`
for dependencies before deleting compatibility names.

The first implementation tranche migrates the checker and observation paths.
`FVMain` must consume the shared observations and preserve the certificate
schema, keys, labels, reasons and values. The existing `E1.SSPRK3.observeShared` in
[`SharedSSPRK3.lean`](../CFDLean/Exec/E1/SharedSSPRK3.lean) already reads all five
outputs from the shared tableau. Reuse its whole-structure equality
`observeShared_eq`. Rebind the existing `checkTrace_shared_sound`,
`checkPropagation_shared_sound` and `real_shared_cell_bound` to active
shared checker proofs. At the intermediate revision, prove
`observe_output` by equality with the old observation and its old output
theorem. The successor statement relates the output to the shared SSPRK3
tableau with `uniformBurgersFirstOrder` and `axpby`. Retire the old
`ssprk3StepArray` body and the old output theorem after all consumers migrate,
keeping the original theorem and executable at the functional archive. FP3 native issuance requires its
own run binding under the separate [FP3 contract](https://github.com/rois1995/CFD_Lean/blob/32c08ef/specifications/CONTRACTS-FP3-proposal.md).

Retire the `eulerStepArray` body, its obsolete dispatch and the old-only proof
and benchmark callers only after all of their other consumers are migrated.
The legacy FV1D and indexed Euler reference paths have their own C3 inventory
entries. The published reference artifacts and their original commands stay
reproducible at the archive commit. The live verifier must keep historical
type comparisons scoped to the exact archived declarations. Live theorem
lookup and guarantee dispatch use the active inventory.

## Replay and acceptance

1. Reproduce the accepted one-step, fixed-step and SSPRK3 native replay from
   their pinned checkout and toolchain. Compare returned values and rejected
   controls against the live checker, including malformed trace shape, width or
   timestep decoding, budget equality and over-budget rejection, and injected
   word changes at a positive prefix.
2. Run the existing `fv1d` E1/E1S end-to-end case files with both compiled
   checkouts. Compare all recorded stage words, the coefficient words, exact
   rational prefixes and rejection dispositions. Build and verify on the same
   architecture and record executable digests, dependencies, compiler and
   runtime. Treat the observed native equality separately from the Lean
   arithmetic equality.
3. Audit the live driver, checker and theorem closures. Before removing the old
   numerical body, cover every remaining consumer and compare the reached live
   expressions with the archive to detect a renamed or inlined copy. Run the
   applicable existing compatibility, replay and performance gates.
4. Review the shared executable crosswalk and the exact theorem bindings
   before accepting the migration. Keep the full retirement gate open until
   the old body, its deprecated production dispatch and its active proof
   dependencies are gone.

The archived standalone SSPRK3 control checks 30 stage words, both positive
prefix bounds and nine rejected inputs inside the original executable. The
paired replay requires its exact success verdict and records the digest of
that control source. The separate shared SSPRK3 replay compares complete
structured outputs across revisions and against the independent oracle.
