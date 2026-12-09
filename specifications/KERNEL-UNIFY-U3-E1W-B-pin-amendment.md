# U3 · E1W-B Burgers restart certificate binding proposal

**Decision requested.** Freeze the shared numerical binding of the accepted
offline E1W-B checker for first-order uniform periodic Burgers with Forward
Euler and SSPRK3. The proposal base is
`cc18f0b446b557412fde4d3ab93ca21065f7d961`.
[U3 plan](KERNEL-UNIFY-proposal.md#u3-pin-amendments) ·
[E1E predecessor acceptance](../reviews/KERNEL-UNIFY/U3-E1E-Acceptance.md) ·
[Accepted E1W-B result map](E1W-B-results.json)

## Principles compliance

- Reuse the periodic mesh, first-order reconstruction, Rusanov transfer and
  ordered gather in the proved indexed Burgers FE. Reuse
  `Interval.Method.sharedStep` and its existing `@[csimp]` equality from the
  accepted E1I-B binding. Use the same one-stage FE on Float and ℚ.
  [Principles §§7, 10, 17–18](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable) ·
  [Sequencing §5](../roadmap/SEQUENCING.md#5-extensible-pde--physical-model-capability-architecture)
- Use the **pure `Id` tableau** for native and rational SSPRK3. The checker
  uses `Except` for word validation, the CFL cap, stage-local restart
  contraction tests and the discrepancy budget. These checks stay in the
  existing order outside the tableau and consume the same stored stage
  observations and restart radii.
  [Principles §§1–2 and 11](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof)
- Compare all native words, rational defect and prefix values, the weighted
  budget and the first rejection reason, prefix and stage. Preserve the
  qualification matrix and the compiled checker time gate. Record paired
  times on the same runner. Machine claims retain faithful compiled execution,
  Float.Model agreement, faithful word recovery and exact provenance.
  [Principles §§12 and 14](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added) ·
  [Sequencing §13](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic)

## Claims and hypotheses

The accepted certificate concerns the exact-real discrete trajectory at the
decoded binary64 inputs and recorded timesteps. It retains the same radius
recurrence, locally checked product boxes and contraction guards, the
`2 A dt ≤ dx` cap and separate `4 A dt ≤ dx` fast path, exact rational ideal
SSPRK3 weights, the binary64 coefficient word check and the original timestep,
shape, resource, word, endpoint and weighted-budget guards. The scope
continues to cover uniform periodic first-order Burgers FE and SSPRK3 and
excludes other integrators, meshes, reconstructions, models and continuum
error claims.
[Accepted scope](E1W-B-proposal.md) ·
[Independent E1W-B acceptance](../reviews/E1W-B/Acceptance.md)

## Executable crosswalk and pins

Add the arithmetic bindings to `RestartArithmetic.lean` and the soundness
theorem to `RestartSoundness.lean`. The arithmetic module imports
`CFDLean.Exec.E1.SharedInterval`. Add the native stage binding and factor
the numerical call sites in `RestartChecker.lean`. The two executable
equalities below use `Interval.Method.sharedStep_eq`. For the rational step,
prove that the accepted intermediate arrays have size `n` and use this to
identify every `view` and `ratMix` with the array state and `axpby`. The
rational FE equality also applies to the two FE defects in the SSPRK3
stage-local radius propagation.

```lean
def sharedRatEuler {n : ℕ} (dx dt : ℚ) (u : Fin n → ℚ) : Array ℚ :=
  Method.sharedStep .forwardEuler dx dt (Array.ofFn u)

def sharedRatStep {n : ℕ} (method : Method) (dx dt : ℚ) (u : Fin n → ℚ) : Array ℚ :=
  method.sharedStep dx dt (Array.ofFn u)
```

```lean
def sharedNativeStages (method : Method) (dx dt : Float) (old : Array Float) : Array (Array Float) :=
  let step := Method.sharedStep .forwardEuler dx dt
  match method with
  | .forwardEuler => #[step old]
  | .ssprk3 =>
    let tab := FV.ssprk3Tableau (0 : Float)
    let slots : Vector (Array Float) 6 := FV.runTableau.evaluate (M := Id) tab
      (T := Unit) (fun _ _ _ => ()) (fun _ _ _ => step) (fun _ => axpby)
      () () old tab.count (Nat.le_refl _)
    #[slots[1], slots[2], slots[3], slots[4], slots[5]]
```

Factor the checker functions that evaluate a numerical kernel through one
proof-carrying selection of `nativeStages`, `ratEuler` and `ratStep`. Each
selected operation comes with equality to its accepted operation. Reuse this
worker for the accepted `check` and for `checkShared`. Keep the old public
names and theorem types, including `ValidStep`, `CheckedTrace` and
`CheckedRun`. Use the equality fields to construct the same witnesses and
result type in both paths. Apply the selection to the native word binding,
the two local FE defects and the final rational defect. All other validation
and proof construction use the same code. Verify the exact worker edits
against the proposal-base modules and keep the historical source blobs and
accepted result map identifiable.

Record `sharedNativeStages_eq`, `sharedRatStep_eq`, `checkShared_eq` and
`checkShared_sound` as separate raw-type pins `U3-E1W-B-N`, `U3-E1W-B-R`,
`U3-E1W-B-E` and `U3-E1W-B-B`. The supporting `sharedRatEuler_eq` proves
`sharedRatEuler dx dt u = ratEuler dx dt u` for all `n`, widths, timesteps
and states. The two checkers return the same dependent `CheckedRun` type
and agree as entire `Except Rejection` results.

```lean
theorem sharedNativeStages_eq (method : Method) (dx dt : Float) (old : Array Float) :
    sharedNativeStages method dx dt old = nativeStages method dx dt old

theorem sharedRatStep_eq {n : ℕ} (method : Method) (dx dt : ℚ) (u : Fin n → ℚ) :
    sharedRatStep method dx dt u = ratStep method dx dt u

theorem checkShared_eq (method : Method) (dxWord : Float) (budget : ℚ) (count : Nat)
    (coeffs : Array UInt64) (initial : Array Float) (steps : Array Record) :
    checkShared method dxWord budget count coeffs initial steps =
      check method dxWord budget count coeffs initial steps

theorem checkShared_sound {method : Method} {dxWord : Float} {budget : ℚ}
    {count : Nat} {coeffs : Array UInt64} {initial : Array Float} {steps : Array Record}
    {run : CheckedRun method dxWord budget coeffs initial steps.toList}
    (accepted : checkShared method dxWord budget count coeffs initial steps = .ok run) :
    value dxWord = some run.dx ∧ 0 < run.dx ∧ CoefficientsOK method coeffs ∧
      initial.mapM value = some run.first.rats ∧
      @PrefixSound run.n run.nonzero method dxWord run.dx budget initial
        (real run.first.vec) 0 steps.toList run.reports
```

The original freeze record is `f542fc803daeb46267cdb95d71a7224053495608`,
its frozen inputs are pinned at `bf34b22a0908043f3ca8d9e0e60bab56626c49d7`,
and the independent implementation acceptance is for
`8e6c8ffcdb3ee8190e0814a222bb443d1f0acd8c`. Keep E1W-B-1 through E1W-B-4,
their six accepted declaration types, the original archived evidence and all
earlier U3 pins. Reuse the E1W-B result map's frozen kernel, oracle and
toolchain digests. Pin these additional proposal-base inputs.

| Path | SHA-256 at the proposal base |
| --- | --- |
| `CFDLean/Exec/E1/RestartArithmetic.lean` | `4663e39bc571fc3f15e3810309d4d4d2adbdaee51573d119665d9863f4d8dc99` |
| `CFDLean/Exec/E1/RestartChecker.lean` | `c09278a118b820de6c7934c766bbead9c8174b9713bc7c28544f3411089a5589` |
| `CFDLean/Exec/E1/RestartGuard.lean` | `562e17ce965c465b939fd9441f8fb2d56f3a51796c51ddbcce12377b260d0596` |
| `CFDLean/Exec/E1/RestartSoundness.lean` | `93466c6cb4fce7b1b5aa9c76da9693537e525dd1628569e1d432589ab7bb39db` |
| `CFDLean/Exec/E1/RestartTrajectory.lean` | `f196a3163fb795f08eb7200a314d46acb6563d5308e2bc9aefc6aec20b760a89` |
| `CFDLean/Schemes/Burgers/RestartContraction.lean` | `9b20db2dd168b142a54cae9ea75ca05a80a1fdfef3592ccef159ade00833d682` |
| `CFDLean/Exec/E1/SharedInterval.lean` | `4056fbed584e57d767f6224b4d4e9b74f3059becb2d45cc3d07e43a1ad4f1c6c` |
| `CFDLean/Exec/FV/Tableau.lean` | `0c609a7f04c483bd3965ead4c4c1eae958312c4eabfa02f660ee93422cf2fca8` |
| `benchmarks/E1WBReplay.lean` | `ed3aa8121c37ad8b82478320be0743f770face903e5a8b7a3151cf5863659885` |
| `benchmarks/ReviewCases/e1w_b_burgers_oracle.py` | `a3e5640fbba90417cae6f6c8f84d70d172f17bc8d3297b740734349ec0b156e2` |
| `benchmarks/ReviewCases/e1w_b_compiled_replay.py` | `286f6b45ae350308691cb332668b7eea50370bea22c57fac5fe176ce44c774d3` |
| `specifications/E1W-B-results.json` | `86b21a331b248726f592dbefa893ff5251175db507fecaa70cded212af5ff9e5` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lake-manifest.json` | `15607fa372b965d83bd80517c694e8dddf7ea9841212572e828ca8814c9f0f06` |

## Preliminary paired replay

On the frozen 64-cell sine fixture at planning CFL 0.5, the legacy checker
and a temporary shared-kernel prototype each accepted 1,000 SSPRK3 steps.
The two runs and the frozen independent oracle agreed on every rational
prefix and all five stage-word rows at every step. The shared prototype
selected the proposed three kernels using local compilation equalities.

The paired `lean --run` measurements used Lean 4.36.0 on Linux x86_64,
Intel Core i7-9700. Checker-only elapsed times were 23.887 s for the
legacy checker and 26.822 s for the shared prototype, a ratio of 1.12× in
this trial. These preliminary measurements use the Lean evaluator. The
compiled qualification still requires the full matrix on a shared runner.
The paired output SHA-256 after removing the timing line was
`fdba19c5d3695a26e9ad915ab7c7365e5a550783514fbc2efdeff9fdd60bc7c0`.

## Acceptance checks

1. Check equality of the complete FE and SSPRK3 native stage arrays, the
   rational FE and ideal rational step, the complete checker result and
   the transported prefix theorem. Bind the four frozen theorem types in
   `specifications/KERNEL-UNIFY-U3-E1W-B-results.json` and retain all inherited
   result, source and raw-type checks.
2. Build the legacy `e1WBReplay` and new `e1SharedWBReplay` checker replay
   targets on the same runner.
   Compare the stored FE and all five SSPRK3 outputs at every step, exact
   rational defect, weighted prefix and per-cell consequences with the frozen
   oracle. Replay the two short signed controls, all existing rejection
   controls and both 64-cell fixtures (sine and square) for FE and SSPRK3 at
   planning CFL 0.5. Require all 1,000 steps, weighted budget `2^-38` and
   strict checker time below 60 seconds per accepted qualification run. Keep
   the rough contraction and over-cap rejections at prefix 1, including
   decoder, coefficient and stage-specific rejection checks. Measure each
   checker with the same records, isolating record generation from timing.
3. Record the frozen proposal, replacement revision, dependency and
   toolchain digests in `specifications/KERNEL-UNIFY-U3-E1W-B-bindings.json`.
   Archive the exact native outputs and rational prefixes as a hosted replay
   artifact. Bind its digest, the normalized outputs and prefix digests,
   commands, executable digests, runner context, rejection outcomes and
   paired timings in `evidence/E1/u3-shared-restart-burgers-native-replay.json`.
   Verify the committed evidence through the original exact oracle and require green
   Integration and Documentation CI and independent review at the exact
   replacement commit.
