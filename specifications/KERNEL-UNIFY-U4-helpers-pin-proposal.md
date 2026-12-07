# U4 · SSPRK3 readout and indexed FE pin amendment

**Decision requested.** Freeze the KU4-T and KU4-I helper statements and the
scope of their source-pin amendment at the post-KU4-D baseline
`37c33bf31a3ae62a9bf650045ecfc9b295cba341`. The two helpers factor existing
readout and equality code. The exact rational theorem specializes the
accepted Burgers Forward Euler equality. Implementation and acceptance
follow this review as separate gates.
[U4 freeze](KERNEL-UNIFY-U4-proposal.md) ·
[Result map](KERNEL-UNIFY-U4-results.json) ·
[KU4-D review](https://github.com/rois1995/CFD_Lean/pull/191#issuecomment-7495432212)

## Principles compliance

- Use the existing pure tableau evaluator and indexed periodic FE step.
  Preserve the observation order, arithmetic profiles, transfer and incidence
  order, and array representation. Keep the effectful Euler and MUSCL
  checkers on the existing monadic tableau with their rejection order intact.
  [Principles §§1–2 and 10–11](../roadmap/PRINCIPLES.md#10-time-evolution-is-more-general-than-one-fixed-explicit-step)
- Use the accepted rational instance for the FE theorem. Keep legacy
  references, acceptance domains, floating-point operation order and compiler
  substitutions. Check the compiled controls separately from Lean equality.
  [Principles §§12, 14 and 17–18](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added) ·
  [Sequencing §§13–14](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic)

## Claims and hypotheses

### KU4-T · Pure autonomous SSPRK3 readout

In `CFDLean/Exec/FV/SSPRK3Slots.lean`, in namespace `CFDLean.Exec.FV`,
define the helper below. Run `runTableau.evaluate` once with `M := Id`,
`T := Unit`, a constant step callback and the supplied blend. Return
evaluator slots 1 through 5, omitting the input at slot 0. The order theorem
states the old expressions using the same coefficients and operand order.

```lean
def ssprk3Slots {α X : Type} [Scalar α] (one : α)
    (step : X → X) (blend : α → X → α → X → X) (u : X) : Vector X 5

theorem ssprk3Slots_eq {α X : Type} [Scalar α] (one : α)
    (step : X → X) (blend : α → X → α → X → X) (u : X) :
    ssprk3Slots one step blend u =
      (let first := step u
       let second := step first
       let stage := blend Scalar.threeQuarters u Scalar.quarter second
       let third := step stage
       #v[first, second, stage, third, blend Scalar.third u Scalar.twoThirds third])
```

Use the five results in `SSPRK3.observeShared` in the same record fields,
and use their array in the SSPRK3 branch of `Restart.sharedNativeStages`.
Retain the separate one-stage FE branch in restart. Preserve the statements
of `observeShared_eq` and `sharedNativeStages_eq` as producer witnesses.
The monadic `ssprk3Tableau_autonomousM` paths retain their existing callbacks
and early exits.

### KU4-I · Indexed periodic FE array bridge

In `CFDLean/Exec/FV/IndexedPeriodicFE.lean`, in namespace
`CFDLean.Exec.FV.Periodic1D`, define the following array readout of
`Internal.advanceIndexedProfile` with its corresponding Rusanov transfer.
Use the existing `advanceIndexedProfile_get` equality to prove the array
statement. It covers every profile and every `n`, including zero and one.

```lean
def advanceIndexedArray {α S : Type} {n : Nat} [Scalar α]
    (profile : Internal.ArithmeticProfile) (width : Fin n → α) (one : α)
    (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one))
    (stencilCells : Fin n → Array (Fin n)) (half time dt : α)
    (u : Fin n → S) : Array S

theorem advanceIndexedArray_eq {α S : Type} {n : Nat} [Scalar α]
    (profile : Internal.ArithmeticProfile) (width : Fin n → α) (one : α)
    (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one))
    (stencilCells : Fin n → Array (Fin n)) (half time dt : α)
    (u : Fin n → S) :
    advanceIndexedArray profile width one model coordinates reconstruct stencilCells half time dt u =
      Array.ofFn (Internal.periodicStep profile width one model coordinates
        reconstruct stencilCells half time dt u)
```

Keep these four proof sites and their current statements. Replace only the
common indexed materialization and repeated array-extensionality step.

| Proof site | Profile, state and stencil |
| --- | --- |
| `E1M.sharedLimiterStep_compiled` | `.uniformBurgers`, scalar, the existing limiter and predecessor/current/successor stencil. |
| `Interval.indexedFirstOrder_eq` | `.uniformBurgers`, scalar, first order and a one-cell stencil. |
| `Interval.Method.sharedStep_compiled` | Reuse that FE equality in the existing FE/SSPRK3 schedule. |
| `Interval.sharedEulerFE_compiled` | `.fv1d`, the existing three conserved components, first order and a one-cell stencil. Preserve the supplied square root and admissibility check. |

In `CFDLean.Exec.E1.Restart` in `RestartArithmetic.lean`, add the
following equality with `open scoped CFDLean.Exec.E1`. Its proof is
`eulerStepArray_eqGeneric` instantiated with the accepted `ratScalar`.
Use it in `sharedRatEuler_eq` after reducing the existing FE schedule and
preserve that theorem's statement and both rational step definitions.

```lean
theorem eulerStepArray_rat_eqGeneric (dx dt : ℚ) (u : Array ℚ) :
    eulerStepArray dx dt u = FV1D.Compatibility.uniformBurgersFirstOrder dx dt u
```

## Executable crosswalk and pins

The table gives the allowed edits to existing Lean files, their SHA-256 at
the proposal baseline and every overlapping U3 live dependency check.
Ledger names in the last column refer to
`specifications/KERNEL-UNIFY-U3-<name>-bindings.json`. The two new modules
import the existing generic implementations. Keep `Tableau.lean`,
`Periodic1D.lean`, `SpatialCompatibility.lean` and the public umbrella
unchanged. The helper modules enter the build via their consumers.

| Existing file in `CFDLean/Exec/E1/` | Baseline SHA-256 | U3 binding checks |
| --- | --- | --- |
| `SharedSSPRK3.lean` | `e27c29bbd7a7a67e26931f8b1f4aac51959716b604aa4cc369c6cda520a8ca06` | E1S, E1M, E1I-B, E1I-M, E1E, E1W-B |
| `RestartChecker.lean` | `2d01d4ad96c4660618a4f6d781ded3b4454d503e59f34c1d055609751547e72b` | E1W-B |
| `SharedLimiter.lean` | `6b05adc04cc9d43b9447e6c0db60a2aab183585699a8a1a37244fb48a340b2d3` | E1M, E1I-B, E1I-M, E1E, E1W-B |
| `SharedInterval.lean` | `4056fbed584e57d767f6224b4d4e9b74f3059becb2d45cc3d07e43a1ad4f1c6c` | E1I-B, E1I-M, E1E, E1W-B |
| `EulerInterval.lean` | `25e63c981298057192c2ab6f3e528e11fea1cd279ab26a2a32758dd1017f40e0` | E1E, E1W-B |
| `RestartArithmetic.lean` | `7c6083f54a115b307232026e770c1968266d58dd62a529c799a1a60677c3f046` | E1W-B |

Preserve the accepted U3 ledgers, archived evidence and their original
revision and digest checks. A separate U4 ledger binds the freeze,
implementation source revision, exact bytes of the six authorized
replacements and two new helper files, and new replay records. In
[`scripts/verify.py`](../scripts/verify.py), apply the successor only to the
listed live dependency checks and only if their previously expected bytes
match the U4 baseline. Verify current bytes and implementation-revision
blobs against the new ledger, including the new imports. Check every
unlisted file against its existing pin and keep the old revision-based
checks. Preserve the existing raw types and axiom policies. Record the new
supporting theorem statements with the implementation proof and its audit.

## Acceptance checks

1. Freeze this amendment after required CI and independent scope review on the
   exact head. Before implementation acceptance, check the three helper
   theorem statements, both migrated stage producer equalities, all three
   existing compiler substitutions, and their accepted public types. Check
   empty and singleton FE inputs and the five ordered SSPRK3 observations.
2. Run the existing shared E1S, E1M, E1I-B, E1I-M, E1E and E1W-B compiled
   replays on the pinned toolchain and runner. Use each accepted case,
   positive oracle and negative controls. Compare all recorded stage and
   coefficient words, bounds and first failure, including the structured
   driver replays used in the original acceptances. Check affected `fv1d`
   routes with the same case inputs and output-byte gates. Record the
   candidate, executable digests, runner context and check results.
3. Preserve E1W-B's 1,000-step qualification and 60-second checker gate.
   Run the Integration and Documentation checks and the applicable
   sandboxed comparator. Obtain independent acceptance of the exact
   implementation head before treating those pins as active.
   [E1W-B acceptance](../reviews/KERNEL-UNIFY/U3-E1W-B-Acceptance.md)
4. Use this tranche for the helper migration and its evidence. KU4-C legacy
   cleanup and the E1E cost investigation have their own implementation
   reviews. E1T and the U5 certificate work remain separately scoped.
