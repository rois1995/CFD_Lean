# CONTRACTS C3 · Retire the periodic array step reference bodies

This tranche covers the remaining original Burgers array functions `eulerStepArray`, `ssprk2StepArray` and `ssprk3StepArray`. The current files that mention them include the signed E0 challenges, their exact-real refinements, E1 historical replays, the older dyadic interval reference and the FP2 local word proof. Freeze the archive revision once the live replacement proofs and equality crosswalk are both present in an integrated revision.

## Principles compliance

Apply principles 2, 7 through 12, 14 and 18. Retain the scalar arithmetic and stencil conventions used by the shared runtime. Keep the original signed statements, comparator and native observations in an immutable checkout. Prove the new live statements from the shared finite-volume operator and the existing mathematical Burgers definitions. The archived results remain reproducible there with their original theorem names and raw types.

## Shared arithmetic boundary

Extract `Scalar`, its instance priorities and binary64 instance, the scalar Burgers operations `Scalar.burgersFlux` and `Scalar.rusanov`, periodic index bounds `succ_mod_lt` and `pred_mod_lt`, and the array utilities `axpby`, `run`, `sumArray`, `maxArray`, `minArray` and `totalVariationArray`. The two Burgers operations remain the common scalar flux and numerical transfer used by uniform and MUSCL paths. Keep the names and bodies byte-identical across the move. The shared kernel and tableau import that layer. The historical SSP dispatch imports the three legacy step definitions explicitly. The current spatial and autonomous compatibility modules still import that dispatch for their historical comparison theorems. Before the retirement checkpoint, split the shared FE and autonomous schedule into modules whose imports exclude those comparison bodies. This extraction checkpoint changes only the arithmetic and array declarations, their affected imports, and the audited E0 module bindings. Preserve the accepted periodic arithmetic profile and test the Float words before and after the extraction.

The extraction checkpoint keeps the legacy step declarations present. It moves only the shared scalar and array declarations and replaces the imports that need only those declarations. Verify each physical file against its candidate digest before resolving historical source checks against the exact predecessor. Run the existing trusted challenge and pin checks, then compare the Euler checker executable closure with the frozen digest for the archival replay. The full qualification uses the hosted compiled replay to verify the native words and bound outputs at the new module layout.

## Array implementation migration

The uniform array API delegates Forward Euler to the shared periodic Burgers spatial operator and uses that operator in every shared SSPRK2 and SSPRK3 stage. The compatibility declarations preserve the signed E0 raw statements and the binary64 bindings still exercised by FP2. The rational cast, the dyadic interval proof and the FP2 finite-word trace use the shared per-cell equality to derive their original conclusions. The field instrumentation, finite-flag conjunction and independent FP2 challenge are unchanged. The archive revision preceding the body migration is `ff92cd9e905451a08dec6e4baefcd24bdb298c78`. Historical checks resolve its source only after the verifier has checked the exact successor sources.

The remaining archival step needs live shared statements and independent comparisons before deleting the compatibility names. Until that disposition lands, the native replay and signed challenges continue to exercise them.

## Live dyadic Burgers enclosure proofs

The dyadic scalar layer supplies the interval arithmetic and collection proofs
used by the shared Forward Euler and SSPRK3 enclosure relations. The signed
legacy enclosure theorems retain their original types and derive their results
from those shared relations. The dependency audit requires the direct checker,
adapter and their shared proof closures to exclude the signed legacy
enclosures and array steps. The original checker, step equality and archived
replay still compare the legacy and shared transitions on their existing scope.

## Archived dyadic Burgers checker

Retire the original non-indexed interval checker, its specialized enclosures
and its whole-result comparison theorems after the live and historical
transitions have been proved equal. The
[dyadic archive map](CONTRACTS-C3-e1ib-archive-bindings.json) binds all five
signed historical declarations and the three corresponding live proof
statements. The two comparison theorems remain reproducible at the archive
where both sides exist. The Euler closure audit pins the resulting exact
closure and compares its original rows after restoring the module name
in precisely the three moved private scalar helpers and their instance.
All original Euler operation, executable and verdict controls still apply.
The production checker uses the original shared
checker interface and its accepted soundness statements.

Build the superseded interval replay only from the clean pinned checkout.
The shared controls retain the independent rational oracle, the exact
words and bounds, and the coverage of each rejection from the accepted
replay. CI also rebuilds the existing U5 control at its own pinned revision
to compare the direct interval checker and its endpoints.

## Archived one-step Burgers certificate reference

Keep the runtime checker and its shared per-cell guarantee in the active
package. The [E1 archive map](CONTRACTS-C3-e1-archive-bindings.json) binds
the three original cast and budget statements to the pinned checkout and
records the three shared successor types. The active trajectory fixtures
use the shared periodic Forward Euler step. The original executable builds
only in the shared historical checkout. CI compares the independently
accepted words, exercises the unchanged budget controls, and records the
exact archive and live binaries.

## Shared proof dependencies

The real Burgers profile now uses the shared uniform update directly in its
refinement proof. The interval MUSCL proofs unfold the selected implementation
without invoking the old dispatch lemma. The C3 closure audit checks all three
proofs for references to the array aliases and dispatch lemma. The
existing signed types and the original proof sources remain bound to their
respective revisions.

## Checker retirement review

The independent cumulative review of [#302](https://github.com/rois1995/CFD_Lean/pull/302),
[#303](https://github.com/rois1995/CFD_Lean/pull/303),
[#304](https://github.com/rois1995/CFD_Lean/pull/304) and
[#305](https://github.com/rois1995/CFD_Lean/pull/305) accepted the following
at integrated revision `f6ca49a5f89c460f4650817542b814f0262d496c`.

- The shared scalar extraction preserves the interval comparison before retirement.
- Five original dyadic declarations remain reproducible in the pinned archive.
  Three have live successors. Two comparison theorems remain in the archive
  where both sides can be compiled. The Euler audit permits only the four
  exactly pinned closure rows affected by relocating the scalar helpers.
- The three original one-step E1 declarations and their compiled replay remain
  reproducible in the pinned archive. The live checker and per-cell guarantee
  preserve the hypotheses and pass the pinned word and rejection controls.
- The three shared Burgers proof consumers are independent of the array aliases
  and old dispatch lemma. Their signed types and the executable bodies are unchanged.

The [final CI](https://github.com/rois1995/CFD_Lean/actions/runs/48889298716)
qualifies the matching merge tree. Its linked
[archive replay](https://github.com/rois1995/CFD_Lean/actions/runs/48889298615/artifacts/16579492179)
matches all six groups of frozen observations. The live
`eulerStepArray_eqGeneric` witness still supports remaining references to the
old uniform array entry point until their own retirement.

## Uniform independent verification and dispatch

Verify the shared Burgers Forward Euler and SSPRK3 steps and the SSPRK3
prefix results against the original independent E0 Rusanov map. Use the same
decoded data, CFL, array representation and diagnostic definitions. The
six new comparator goals match the six original E0 obligations by definitional
equality while the original names are still present. The original signed
challenge still runs under its accepted comparator. The active dependency
audit checks the new bridge from the independent challenge through the shared
schedule.

The shared U-I dispatch proof covers every case of the original selector
table. Its uniform first-order cases use the shared schedule. The graded,
MUSCL and WENO cases retain their existing selectors and expressions. Qualify
this proof before changing the displayed exact-real dispatch witness.

## Uniform array deletion amendment

The [archive and successor ledger](CONTRACTS-C3-uniform-array-archive-bindings.json)
pins the integrated #306 tree. Both the original and shared E0 comparators
and both FP2 local comparators passed on that tree. Use it to reproduce the
original signed types, proof bridges, comparator sources and tooling. Preserve
the original human sign-off at its original revision.

Remove the three uniform array aliases from the active package after moving
their consumers. Archive the thirteen catalogued statements and two internal
refinement helpers listed in the ledger. Point the manifest to the shared U-I
dispatch proof. The FVA-B crosswalk retains both equalities through
`burgers_stepArray_eq_shared` and `burgers_stepArray_refines`. Specialize
the shared schedule refinement, size, stability and conservation theorems to
recover the corresponding FE, SSPRK2 and SSPRK3 conclusions.

Extend the shared E0 comparator with the four arithmetic and diagnostic
obligations using the same operations and mathematical expressions. The
six step and prefix obligations stay in that comparator. Run the signed
ten-obligation comparator from the archived checkout. The named archive
crosswalk retrieves each original type from its declaration and derives it
from the shared successor. Its ten proposition equalities preserve the
independent E0 challenge boundary.

Use the `archive_revision` in the ledger for the signed E0 and original FP2
comparators and the native E1 trajectory and propagation controls. Use the
separate proof revision for the crosswalk. That commit contains the original
declarations and their replacements, so Lean can check the original types
directly. Both checkouts use their own pinned Lean and dependency manifests.
The active E1 trajectory control still checks the accepted and rejected
budgets and all three word vectors on the shared FE step. CI compares its
output byte for byte with the archived control and checks the archived output
against the digest of the previously qualified observations.

To reproduce the crosswalk, check out
`44fe4e34607a40cb789405d46810f27e969dded6` and run

```sh
lake build --wfail CFDLean.Exec.FV1DRefinement CFDLean.Verification.BurgersE0Verify CFDLean.Verification.BurgersE0SharedVerify
lake env lean -DwarningAsError=true benchmarks/C3UniformArrayArchiveCrosswalk.lean
```

On the signed archive checkout, build the original E0 bridge and run
`lake comparator --paranoid --config Challenges/BurgersE0.comparator.json`
with the sandbox configuration from its pinned comparator workflow.
The active tree runs the shared E0 comparator under the same kernel policy. [Hosted crosswalk and comparator run](https://github.com/rois1995/CFD_Lean/actions/runs/48918861855).

Keep the E0b and E0c comparator obligations and rerun both comparators on
the active tree. Their archived baseline is recorded in the ledger. The
archived alias dependency audit does not reach either E0b or E0c proof.
The pinned historical trusted sources remain reproducible in the ancestor
checkout recorded above.

The FP2 local comparator and its three original statements run in the
archived checkout. Run the independent FP2 shared comparator on the current
tree and keep the active FP2 trajectory and run controls. Use the pinned
`fp/stage.sh`, toolchain and dependency manifest from the checkout being
tested before invoking its FP2 comparator. The active bridge, archive bridge,
configuration and output are all identified by exact source and tree.

The archived checkout must reproduce the existing evidence and comparator
results. The active package must prove the live successors, compile its
runtime and checker controls, and pass native word, rejection and performance
comparisons. Audit the full active dependency graph for the retired
definitions, including proofs and compiler replacements. The generic FV1D
face and step APIs have their own remaining retirement obligations.

## Accepted statement dispositions

- Preserve the original E0 contracts and human sign-off at their original statement and trusted challenge revisions. Record the archive revisions and original raw type digest per migrated declaration. Keep the existing signed references available from the active catalogue as historical evidence.
- Publish the live shared Burgers FE, SSPRK2 and SSPRK3 real refinements and the bounds, conservation and all-prefix certificates that depend on them. Preserve the quantifiers and guarantee coverage. The replacement hypotheses may be weaker and the conclusions may be stronger. Any claim that moves from the live catalogue to the archive needs a named disposition, the reason and a reviewed amendment before the live binding can be removed. The crosswalk proves the exact statement relationship before archival without changing signed raw statements.
- Rebind the FP2 and FP3 native word and defect theorems to the actual compiled shared FE and autonomous SSPRK3 bodies. Audit all arithmetic operations before attributing finiteness to any additional operation. FP2 covers Forward Euler and FP3 covers SSPRK3. The SSPRK2 real refinement and available runtime evidence keep their own existing contract scope.
- For dyadic intervals, replace the older uniform Burgers exact-reference expressions with the shared operator and tableau, then prove the same decoded-input, timestep and all-prefix error statement from the live checker. The archived path keeps its original exact-reference definitions and replay range.
- Preserve E1 raw word, rejection and trajectory semantics. Compare the archived E1 FE, propagation, SSPRK3, dyadic and shadow controls against the live checker using the same trace words, limits and failure indices.

## Qualification

Use the accepted Lean toolchain and dependency manifests for the archived and live checkouts. Build each archived executable from its attested source. Record tested trees, binary digests, controls and full parsed outputs. Compare accepted bounds, failed stages and exact rejection reasons. Rerun the affected native cost cases with frozen gates and the applicable independent arithmetic comparators on the same live revision.

Before deleting the old definitions, record every direct and transitive consumer and classify each as live, migrated, or historical. The live proof, runtime, native compiler-replacement and ordinary Lake build dependency graph must reach zero retired bodies. Compare normalized bodies so the deletion cannot be achieved by renaming a duplicate. The ordinary package publishes shared operations and the archive registry. Historical programs are built from the immutable checkout.

The compiled archive comparison runs the shared FE, propagation, SSPRK3, dyadic interval, direct interval and shadow controls on both revisions. It builds the original one-step, SSPRK3 and interval binaries only from the archive and compares its three signed words to the live shared output. The archived SSPRK3 executable checks its original controls and the independent rational oracle checks the live stage words and prefix bounds. The dyadic interval controls compare with the original archive checker and the independent rational oracle. The shadow controls run against independent externally generated centres and expected bounds. Timings are recorded separately from the numerical observations. The hosted report records the two source trees, dependency manifests, executable digests and complete common observations.

The six paired outputs compare complete parsed JSON records, including ordered words, exact rational bounds and rejection controls. Per-case checker timings are removed before the comparison and stored separately. The immutable archive replay allows 900 seconds per executable. The candidate replay keeps 180 seconds per executable and the production restart gate keeps 60 seconds.

The manifest keeps the E0-S refinement identifier. For uniform first-order Burgers it publishes the exact statement of the shared schedule refinement under C3-UNIFORM. The refinement covers Forward Euler, SSPRK2 and SSPRK3. The signed original E0 statements remain reproducible under their original bindings.

## FP2 successor claims

Compare the legacy statements at the original pinned revision and their three shared successors with independent challenges. The new statements prove exact word projection for the instrumented shared kernel, finite operations feeding every output, and a bound on each native word relative to the real shared step. The independent challenge also binds the real shared operator to the mathematical Rusanov step, and the production trajectory proof uses that binding and the shared error claim. The original FP2 names and comparator remain until the successor claims and the replay against the archived build are accepted.

The new shared FP2 statements supply the `Fin` index proof directly for
each array read. Lean can then elaborate the original FP2 compatibility
statements with their own archived proof declarations, as required by the
exact statement comparator.
