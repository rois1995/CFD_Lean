# CONTRACTS C3 · Retire the shared finite-volume legacy paths

Freeze the retirement inventory and start with the superseded Euler interval checker. The inventory was inspected on `develop` at `34ee30775baa0a41d73f01f24f5ed03010ded06d`. [Result map](CONTRACTS-C3-results.json) · [CONTRACTS legacy criteria](CONTRACTS-proposal.md#6-legacy-retirement-c3)

## Principles compliance

Apply [principle 12](../roadmap/PRINCIPLES.md) to historical references and principles 2, 9, 11, 14 and 18 to shared assembly, proof transport and native evidence. Use the existing kernel, tableau, dyadic adapter and generic checker. The first tranche changes proof dependencies and where historical comparison runs. The production dispatcher already selects the shared Euler checker. It needs no new numerical path.

## Initial inventory

Start with the [U4 disposition](../reviews/KERNEL-UNIFY/U4-Acceptance.md#ku4-c-disposition) and [U5 retained checkers](../reviews/KERNEL-UNIFY/U5-Acceptance.md). Expand each group to declaration-level consumers, exact source pins and replay fixtures before its removal. Source and raw-type pins are migration obligations.

| Group | Active obligations and migration target |
| --- | --- |
| Euler interval trajectory | `FVMain` calls `checkSharedEuler`. Its current soundness proof uses `checkEuler_sound` through full-result equality. E1E results and catalog still name the old checker; the original benchmark, paired replay and U4 cost target still execute it. Migrate the active proof to the shared adapter before archival. |
| Other E1 checkers and Euler array reference | Audit the rational one-step and SSPRK3 certificates still called by `FVMain`, the U5 propagation, limiter and restart migrations, and the `eulerStepArray` dependencies in E1 cast and soundness proofs. Preserve each advertised bound, hypothesis, norm, prefix and rejection contract when rebinding it. |
| 1D legacy array step and transfer | `FV1D.stepArray` and `FV1D.face` anchor 1D refinement and indexed Euler comparisons. Separate these historical definitions from the model operations and state representation still used by the shared path. Move accepted real-step claims to shared-statement equivalents before removal. |
| Periodic 2D reference steps | `PeriodicBurgers`, `PeriodicMUSCL` and their compatibility/refinement modules carry the old FE, supplied-factor and SSP witnesses. Separate still-shared slope or rate primitives from retired whole-step bodies. Preserve the signed Burgers statements and the periodic seam replay. |
| Indexed 2D Euler reference | The independent oriented `Euler2D` flux still depends on `FV1D.face`. Follow the cross-dimension dependency through `Fixed2DCompatibility` and the accepted flux refinements before archiving the old transfer. |
| Arithmetic profiles | Inventory every active and proof-only use of `ArithmeticProfile` in 1D and 2D. Migrate profiles individually. A mathematically equal rearrangement that changes Float words needs an explicit compatibility disposition and fresh native evidence for the changed order. |

## C3-E1M shared limiter proof

Prove the active uniform Burgers limiter check directly from the binary64
word equality, the generic per-cell budget and a cast of the shared MUSCL
trace and update. The active U3-E1M-B theorem retains its accepted statement
and operation order. It decodes the admissible inputs, binds the observed
binary64 words to the shared stage, and bounds the per-cell error against the
shared exact-real update. The closure audit rejects a call to the superseded
checker or its whole-step cast. The legacy cast in E1M-1 and checker soundness in
E1M-2 retain their original statements and proofs at the pinned checkout in the
[E1M archive disposition](CONTRACTS-C3-e1m-archive-bindings.json). The paired
native replay runs the original controls there and compares the live words,
exact cells and decisions to the accepted record and oracle.
The report names the earlier qualification and hashes its original binaries.
The archive rebuild has its own source revision and binary hashes. The live
replay checks the whole candidate tree before comparing the observations.

## C3-E1E claims and hypotheses

For the uniform first-order Euler FE and SSPRK3 scope already supported by the production checker, derive its existing accepted verdict theorem from the shared adapter and the generic checker soundness. Preserve the word and coefficient binding, CFL and positivity premises, exact discrete reference, norm and covered prefixes. Retain the successful and rejected outputs and performance obligations at the current scope.

### Live theorem and rejection contract

Keep `CFDLean.Exec.E1.Interval.checkSharedEuler_sound` with its exact type and `U3-E1E-B` binding. The canonical statement is the `checkSharedEuler_sound` entry in the [guarantee registry at the baseline](https://github.com/rois1995/CFD_Lean/blob/34ee30775baa0a41d73f01f24f5ed03010ded06d/catalog/fv1d-guarantee-claims.json#L86), also stated in the [U3 pin amendment](KERNEL-UNIFY-U3-E1E-pin-amendment.md). Its `TraceSound` reference is `sharedEulerExact` with the decoded width and gamma. Preserve that reference and the current shared stage arithmetic. Retiring `eulerStepArray` and changing the spatial FE reference are separate inventory groups. Allow only `propext`, `Classical.choice` and `Quot.sound` in the proof closure.

```lean
theorem checkSharedEuler_sound {method : Method} {count : Nat} {limits : Limits} {params : EulerParameters Float}
    {initial : Array Float} {steps : Array Step} {reports : List Summary}
    (h : checkSharedEuler method count limits params initial steps = .ok reports) :
    ∃ (exact : EulerParameters ℚ) (initialState : Array ℝ) (box : Array Dyadic) (rest : List Summary),
      E1.value params.dx = some exact.dx ∧ E1.value params.gamma = some exact.gamma ∧
      E1.value params.cfl = some exact.cfl ∧ E1.value params.cflMax = some exact.cflMax ∧
      eulerMargin ≤ exact.dx ∧ 1 < exact.gamma ∧ 0 < exact.cfl ∧ exact.cfl ≤ exact.cflMax ∧
      ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial initialState ∧
      Enclosed box initialState ∧ (∀ i (hi : i < box.size), box[i].lo = box[i].hi) ∧
      reports = ⟨0, 0⟩ :: rest ∧
      TraceSound (sharedEulerAdapter method params exact) (sharedEulerExact method exact.dx exact.gamma)
        limits initial initialState box steps.toList rest
```

Freeze this live rejection statement in the same namespace. The returned `Rejection` has `reason : Failure` and `step : Nat`.

```lean
theorem checkSharedEuler_rejection_iff (method : Method) (count : Nat)
    (limits : Limits) (params : EulerParameters Float) (initial : Array Float)
    (steps : Array Step) (r : Rejection) :
    (checkSharedEuler method count limits params initial steps = .error r ↔
      EulerFirstRejection method count limits params initial steps r) ∧
    (EulerFirstRejection method count limits params initial steps r →
      0 < r.step → ∀ steps' : Array Step, steps'.size = count →
        steps'.toList.take r.step = steps.toList.take r.step →
        checkSharedEuler method count limits params initial steps' = .error r)
```

Freeze the specification below. Declare `TraceFirstFailure` and `TraceFirstRejection` in the generic checker module so they can refer to its private `checkStep` and `boundedBudget`. Declare `EulerFirstRejection` next to `eulerSetup`.

```lean
inductive TraceFirstFailure (a : Adapter) (limits : Limits) :
    Nat → Array Float → Array Dyadic → List Step → Rejection → Prop where
  | here {k old box step tail reason}
      (failed : checkStep a limits old box step = .error reason) :
      TraceFirstFailure a limits k old box (step :: tail) ⟨reason, k⟩
  | later {k old box step tail dt words next report r}
      (passed : checkStep a limits old box step = .ok ((dt, words, next), report))
      (rest : TraceFirstFailure a limits (k + 1) step.output next tail r) :
      TraceFirstFailure a limits k old box (step :: tail) r

def TraceFirstRejection (a : Adapter) (p count : Nat) (limits : Limits)
    (initial : Array Float) (steps : Array Step) (r : Rejection) : Prop :=
  if steps.size ≠ count then r = ⟨.shape, 0⟩
  else if ¬ (16 ≤ p ∧ p ≤ 256 ∧ 0 < initial.size ∧ initial.size ≤ 4096 ∧
      0 < count ∧ count ≤ 256 ∧ initial.size * count ≤ 262144) then
    r = ⟨.resourceLimit, 0⟩
  else if ¬ (boundedBudget limits.width ∧ boundedBudget limits.error) then
    r = ⟨.invalidParameters, 0⟩
  else match initial.mapM (fun w => (decode w).bind singleton) with
    | .error e => r = ⟨e, 0⟩
    | .ok box => TraceFirstFailure a limits 1 initial box steps.toList r

def EulerFirstRejection (method : Method) (count : Nat) (limits : Limits)
    (params : EulerParameters Float) (initial : Array Float) (steps : Array Step)
    (r : Rejection) : Prop :=
  match eulerSetup method params initial.size with
  | .error e => r = e
  | .ok exact => TraceFirstRejection (sharedEulerAdapter method params exact)
      eulerPrecision count limits initial steps r
```

The [pinned generic guards](https://github.com/rois1995/CFD_Lean/blob/34ee30775baa0a41d73f01f24f5ed03010ded06d/CFDLean/Exec/E1/IntervalTrajectory.lean#L136) and Euler setup are the source of the constants in the specification. The pinned `eulerSetup` guard order is shape (size modulo three), resource (size zero or above 3072), coefficient words, then parameter decoding. Its first three error reasons are `.shape`, `.resourceLimit` and `.wordBinding`. Parameter decoding forwards its reason. Each has prefix zero. After Euler setup, the generic guards and initial decoding depend only on `steps.size`, `count`, `limits` and `initial`. They never inspect trace entries. The trace steps are numbered from one. The suffix formula keeps the trace shape guard and failing prefix fixed.

Keep `checkSharedEuler` and every reachable executable definition on that path byte-identical to the immutable predecessor. The new declarations and soundness refactor are proof-only. Check the reachable executable expression hashes before archival. The full-result equality already proved at `34ee30775baa0a41d73f01f24f5ed03010ded06d` then applies to the unchanged live checker against `checkEuler`. Archive the equality with that checkout. If a reachable implementation body needs to change, freeze a distinct amendment and prove full-result equality at an intermediate revision containing both versions before archiving the predecessor. Move E1E or U3 result/catalog bindings that refer to removed theorems through a reviewed archival amendment before removal.

## Executable crosswalk and pins

The [production acceptance](../reviews/KERNEL-UNIFY/E1E-Shared-Checker-Acceptance.md) records `checkSharedEuler_eq`, `checkSharedEuler_sound` and the accepted rebind. Use the equality to prove the migration against the exact predecessor before retiring it. Bind the new proof directly to the shared native, interval and real stages. Use `34ee30775baa0a41d73f01f24f5ed03010ded06d` as the immutable pre-retirement checkout and `e9a9722259a5741fc3997c0d9712244f2e96b534` as the existing accepted cost comparison base. The archived full-result equality `checkSharedEuler_eq` and its U3/E1E predecessor statements stay replayable there. In the active package retire `checkEuler`, `checkEuler_sound`, `intervalEulerStep`, `eulerAdapter`, `eulerAdapter_sound` and `eulerExact`, together with the legacy `eulerStage` and `auditedEulerStep` paths and their old-only proof consumers. Reuse setup, packing, scalar enclosure lemmas, audit predicates and the shared tableau. Use the verifier's Lean reachable-expression closure for the active checker and proof, and inspect its reached definitions against the retired definitions at the pinned predecessor. Record the closure and compare identifier-normalized retired bodies with changed reachable definitions, using whole retired definitions and the named stage and interval-step subterms as the comparison units, including their insertion inside an existing body. Pass only with zero retired references, zero structural copies, and an independent diff disposition confirming each numerical operation is supplied by the existing shared stage, scalar arithmetic or generic checker.

Build the archived checkout with its pinned toolchain and dependencies. Run `lake env lean -DautoImplicit=false -DwarningAsError=true --run benchmarks/E1EulerIntervalReplay.lean` and the paired `benchmarks/E1SharedEulerIntervalReplay.lean` on the pinned old checkout. Keep those paired source executables there. Build the live `e1SharedEulerIntervalReplay` from the existing benchmark after removing its legacy comparison mode. Its trace input and JSON verdict format stay identical: `status=accepted` with ordered `summaries` containing exact rational `width` and `bound`, or `status=rejected` with `reason` and `step`. Extend `scripts/replay_e1_shared_euler_interval.py` to replay the same corpus against both archived checker entry points (`checkEuler` and `checkSharedEuler`) and the live shared checker. Compare the entire parsed verdict. The archived programs are `E1EulerIntervalReplay` and `E1SharedEulerIntervalReplay`. Use a verdict-only adapter at the archived revision for uniform trace input where an original target exposes controls only. It must leave the archived numerical implementations unmodified. Adapt the active cost harness in `benchmarks/U4EulerCost.lean` to call the shared checker only, with the old cost executable built at `e9a9722259a5741fc3997c0d9712244f2e96b534`. The functional historical replay and archival binding use `34ee30775baa0a41d73f01f24f5ed03010ded06d`. Both archived checkouts pin Lean v4.36.0 and their dependencies through `lean-toolchain` and `lake-manifest.json`. The cost base's manifest SHA-256 is `15607fa372b965d83bd80517c694e8dddf7ea9841212572e828ca8814c9f0f06`. Build both cost executables in the same CI job with the same compiler, runner image and invocation. If the active toolchain is no longer v4.36.0, freeze a distinct comparison amendment before using the cost result. Record compiler version and identity, CPU, runner image/version, checkout and executable digests alongside the six FE and SSPRK3 results. Preserve the baseline input archive and use the accepted certificate-replay comparison script and 1.2× gate.

The [E1E result map](E1E-results.json), the [U3 dependency ledger](KERNEL-UNIFY-U3-E1E-bindings.json), the [U3 result map](KERNEL-UNIFY-U3-E1E-results.json) and the [production rebind result map](E1E-shared-checker-production-results.json) are the lists of affected historical bindings. Preserve their original bytes at the pinned checkout. In the active verifier record the archival disposition for its E1E frozen dependency digests, U3-E1E baseline and live-source digests, the E1E stage and production binding digests, and the affected E1E raw types in [raw-types.json](../evidence/raw-types.json). Keep the live shared theorem and type unchanged in the theorem and guarantee catalogs. Route the historical comparison jobs to the pinned checkout and keep their original result link and digests. Record the disposition of each existing claim and evidence item in the amendment. Preserve accepted declarations with an equivalent shared statement or a recorded historical binding. Follow existing sign-off requirements wherever a signed statement would change.

### Replay inputs

Use the controls and trace inputs defined by these pinned sources and archive at the functional replay checkout.

| Input source | SHA-256 |
| --- | --- |
| [E1EulerIntervalReplay.lean](../benchmarks/E1EulerIntervalReplay.lean) | `d0d57b413f70498ba954b152656856ae4e1dff065f5808d6ada795b07d5181c9` |
| [E1SharedEulerIntervalReplay.lean](../benchmarks/E1SharedEulerIntervalReplay.lean) | `52651da5c61b870ae974ddd28871092e1f2b4a94c55ffe75e9e6d1e1d5140333` |
| [replay_e1_shared_euler_interval.py](../scripts/replay_e1_shared_euler_interval.py) | `99a181a709a774e2c0db34cdbd280c553746f2275ee5247aabd77635cdcdec0c` |
| [u4-helpers-e1e-native-replay.json](../evidence/E1/u4-helpers-e1e-native-replay.json) | `67c49fa3db85a8db19b85357aa5f024461014d7007e51b22836f15e0654eead7` |

Exercise successful FE and SSPRK3, shape and resource failures at Euler setup and generic preflight, invalid and excessive budgets, nonfinite parameters and initial words, size mismatch, word mismatch, a width and error budget rejection, and a failure after an accepted positive prefix. Compare both archived checkers and the live checker on the same recorded test words, including the first rejected step and accepted rational summaries. Bind any supplementary fixture inputs and executable adapter by digest in the first implementation tranche before its review. For a compile-time guard whose failure cannot be triggered with the frozen executable (such as coefficient words), check the actual words and the rejection branch in the Lean witness rather than modifying the accepted executable in the replay.

## Acceptance checks

1. Show the shared verdict theorem with the existing statement and allowed axioms. Audit its dependency closure for calls to the retired checker and its private numerical path.
2. Run the existing compiled success and ordered rejection controls in the current and pinned historical checkouts. Compare complete results, including the first rejection prefix and serialized evidence. Verify the accepted native replay and cost artifact digests recorded in the [production acceptance](../reviews/KERNEL-UNIFY/E1E-Shared-Checker-Acceptance.md), and apply the accepted same-runner performance gate. A serialization change requires an explicit reviewed disposition.
3. Prove the historical reference can be reproduced from the pinned checkout. Verify the active library, driver, checker and ordinary build no longer import or call retired code. Check transitive proof and build dependencies as well as direct call sites.
4. Freeze the result map and exact amendment before deletion. Review the migration manifest and both replay paths together on the integrated revision.
