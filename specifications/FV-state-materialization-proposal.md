# Shared finite-volume state materialization

Freeze a representation-only extension on `e0834eff1d0cee6e33f6b0fe566702376b15e5d7`.
The [Euler 2D study](../reviews/KERNEL-UNIFY/Euler2D-Materialization-Study.md) identifies
the first new production binding. The same operation should be available to
any finite-volume model whose execution repeatedly reads a computed state,
field or trace. Model selection does not determine where to store. The
boundary depends on the state representation and how the next operation
consumes it.
The [E1E qualification](../reviews/KERNEL-UNIFY/E1E-Stage-Materialization-Acceptance.md)
and the existing unified `fv1d` driver provide the 1D precedents.
The [result map](FV-state-materialization-results.json) records the proposed claims.

## Principles compliance

- [Principles 7 and 17](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable)
  and the [shared kernel architecture](../ARCHITECTURE.md#extending-the-shared-finite-volume-kernel).
  Use the existing component view and indexed step. Reuse an eager component
  round trip across models and dimensions. No new mesh, model, solver loop,
  reconstruction, face transfer, scatter or time schedule is introduced.
- [Principles 10–12 and 18](../roadmap/PRINCIPLES.md#10-time-evolution-is-more-general-than-one-fixed-explicit-step).
  Keep arithmetic and stage order and preserve the original step as the equality
  target. The operator stays polymorphic in the component type. Native binary64
  performance and bitwise replays are separate from mathematical equivalence.

## Claims and hypotheses

- **FV-STORE-EQ.** Given a component view with
  `pack (unpack s) = s` for every state, evaluating the components into a
  fixed-size vector and reading them back yields the original state. Lift the
  equality to arrays or vectors of cells where those containers are used.
- **FV-STORE-INDEXED.** The stored indexed 2D step equals the whole original
  return value, including the updated state, interior transfers and boundary
  transfers. State `firstOrderStepStored_eq` against `firstOrderStep` so it
  composes with the accepted `step_eqGeneric`. The Euler executable retains
  the existing shared step, topology,
  timestep, admissibility checks and output.
- **FV-STORE-REUSE.** Audit existing and candidate call sites in the shared
  execution layer. Reuse the common materialization in existing 1D and
  interval paths when qualification preserves their accepted performance.
  Include Euler, Burgers and advection. Document which boundaries already
  store values, which repeat work, and which show savings in the native build.
  A new production binding needs its own relevant parity and performance evidence.

## Executable crosswalk and pins

The primary insertion is the output-state boundary of the indexed
`Fixed2D.firstOrderStep` path. Its stored wrapper calls the original step once
and changes the representation of only the returned cell state. Bind through
the shared indexed driver or its existing model wiring, without a model-name
branch in the timestep loop. Use the existing scalar step or an identity
storage function for indexed scalar advection. Keep public mathematical
statements and inherited source and revision pins.

| Route | Current storage | Qualification |
| --- | --- | --- |
| Indexed Euler 2D | Cell components can retain prior-step computations | Adopt the shared operator after parity and paired cost checks |
| Unified Euler 1D | `FV1DUnifiedDriver.storeCells` after FE and blend | Compare common helper with the current storage on accepted uniform, graded and reconstructed paths |
| E1E native and audited interval Euler | `EulerInterval.storeEuler` in the stored native schedule and audited stages | Compare the common helper against the current optimized checker, including FE, SSPRK3 and interval rejections |
| Shared face trace lifting | `Kernel.liftCells` already stores component traces | Retain its current boundary and audit repeated consumption outside it before proposing an insertion |
| Burgers 1D and 2D | A stored scalar cell value needs no component round trip. A callable field or reconstructed trace can still recalculate a scalar on each read | Audit periodic and indexed FE and SSP paths. Benchmark a shared storage boundary only when the profile shows repeated reads. Use the affected limiter, stage or certificate controls |
| Scalar advection 1D and 2D | Scalar states can also be exposed as callable fields or traces | Audit shared lift, residual and stage boundaries. Use the accepted uniform, periodic and indexed controls as applicable |
| Other finite-volume instances | The state and storage needs follow the existing mesh and model capabilities | Qualify new call sites with measured repeated work through the same shared abstraction |

The initial implementation may add the shared operation in
`CFDLean/Exec/FV/Kernel.lean` and bind the indexed step through
`CFDLean/Exec/FV/Fixed2DCompatibility.lean` and `FV2Main.lean`.
The 1D reuse tranche may replace local storage implementations in
`FV1DUnifiedDriver.lean` and `CFDLean/Exec/E1/EulerInterval.lean`, subject to
their exact scoped successor checks and independent review. Run existing
replays and benchmark sources, including `benchmarks/U4EulerCost.lean`,
without edits. Added benchmark code, case fixtures, replay wiring, catalog
and evidence may support these bindings.

The audit covers field and trace consumers across the shared mesh and time
layers. This freeze covers auditing and reporting for Burgers and advection,
plus reuse at the pinned storage call sites above under their existing
contracts. A new Burgers or advection binding, a new insertion in a shared
mesh, time or reconstruction layer, or any production edit outside the
pinned scope requires a scoped freeze amendment with baseline pins, affected
callers, equality targets and replay families before implementation.

Initial source pins at the baseline are:

| Path | SHA-256 |
| --- | --- |
| `CFDLean/Exec/FV/Kernel.lean` | `43e3677fb6272479c97b49b65ccf7420d2cb03a6517cfa33736257fee0c414e1` |
| `CFDLean/Exec/FV/Fixed2DCompatibility.lean` | `635a90d00d967bb7ec0cf119da84959d71ac63f5f7969f6cb17b3bf05d60ed55` |
| `FV2Main.lean` | `e5fbdd9ede33cd07314df15d9048ff041ff5c75ae0751e35fb3c10cf2b4d260a` |
| `FV1DUnifiedDriver.lean` | `27f6ea9ef6b07970154bc543c2df6996f4b1f50985ef6d8acbc1f6ebe5c17f1f` |
| `CFDLean/Exec/E1/EulerInterval.lean` | `7527ddbacd1efd951f1161ccb32b6e0d7ebc4dff2825e92851b60831dcdf0dbf` |

## Acceptance checks

1. Prove the generic component law and the whole stored indexed-step equality.
   Keep the existing indexed scalar and Euler one-step fixture results, driver
   admissibility behaviour, and output words.
2. Add a native multi-step Euler regression case with complete binary64 prefix
   records for cell states, interior transfers and boundary transfers.
   Recheck four steps on both study meshes (2 and 4 cells). Use an independent
   binary64 replay in the accepted operation order to check the fourth step,
   or a separately bounded long reference run. A timeout supplies timing
   evidence only. Add a committed indexed Euler case with at least 16 cells
   for multi-step parity and the size control.
3. On one hosted runner, warm both variants and collect six paired native
   samples per row, alternating baseline-first and candidate-first. Batch
   short runs with equal repetitions for each variant and report all samples.
   Divide the candidate median by the baseline median. Require at most
   0.80× on each two-step study mesh, and at most 1.05× on one-step Euler,
   indexed scalar controls and a completing two-step run of the larger case.
   Require the stored four-step runs to complete within the study's 30-second
   bound. Archive commands, SHAs, fixtures, timings and compared words.
4. Qualify 1D reuse against the existing materialized implementation with the
   same paired sampling. Require identical outcomes and at most 1.05× on each
   accepted native driver and E1E row. Also pass the existing E1E gate of
   at most 1.2× against the frozen production baseline on all six native
   rows using its established benchmark. Report evaluator results separately.
5. For Burgers and advection, record the audited call sites and any measured
   repeated reads before changing production. Compare candidates with the
   accepted native route and preserve scalar controls and any affected
   certificates. A model-independent insertion must qualify each affected
   production model.
6. Freeze the proposed scope through independent review. Each production
   binding needs passing CI and independent implementation review of its exact
   revision before merge.
