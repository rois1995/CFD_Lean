# U1 native fv1d dispatch and case-file pin amendment proposal

The [U1 freeze](https://github.com/rois1995/CFD_Lean/pull/150#issuecomment-7444648444)
requires live `fv1d` to use the shared FV kernel and schedule. The [approved additive core](https://github.com/rois1995/CFD_Lean/pull/151#issuecomment-7446390893)
provides the Burgers and Euler selector equalities. The [approved advection tranche](https://github.com/rois1995/CFD_Lean/pull/152#issuecomment-7447928823)
provides the canonical indexed operator and one shared tableau runner. This proposal scopes the
E1E amendment and the related MD-BURGERS-2D 1D driver pin before live dispatch or the advection
case format enters `develop`.

## Principles compliance

[PRINCIPLES](../roadmap/PRINCIPLES.md) §3 and §9 separate model capabilities from mesh-specific
reconstruction and keep scalar reconstruction below the component lift. §10 puts time
composition on the shared tableau. §12 and §14 require the deterministic reference and its
provenance. §17 puts the driver on model capabilities and retains legacy arithmetic profiles
where output words require them.

[SEQUENCING](../roadmap/SEQUENCING.md) §4 and §5 separate the mesh and model data. §10 and §12
retain the driver’s timestep planning, stage checks and stopping rules. §14 requires the
case provenance and reproducible replay.

## Shared driver and stage execution

One constructor builds `Physics S` from the model instance, components, scalar reconstruction,
numerical transfer and `ArithmeticProfile`. The compatibility layer supplies the reviewed legacy
profiles. The canonical profile serves advection through its instance and case decoder. The model
name is inspected at the decode, provenance and `refinementIds` boundaries. The common driver
receives the resolved capabilities and runs the same stage and CFL logic for every case.

`radius` calls `faceSpeedMaximum` over `Model.speed` on the lifted face traces. The old
`burgersRadius` and `eulerRadius` are removed from live dispatch. Their equality witnesses relate
the shared result to the historical speed, owner tie rule and invalid-speed error. The `fv1d`
compatibility profile supplies Euler's native endpoint speed using `Float.maximum`. The WENO
explicit-width preparation from `burgersStageFE` is selected by the reconstruction and mesh/profile
binding before the stages run.

The amendment removes the hand-coded `FV1DDriver.stages` schedule. Observation runs in a
stateful, fallible monad through `runTableau` and the frozen FE, SSPRK2 and SSPRK3 tableaux.
The monadic `observedStep_eq_legacy` witness identifies the former FE input order, labels and
failure propagation. The `eulerStages_eq` and `burgersStages_eq` driver witnesses are restated
against `runTableau`. The 2D stage replay uses the same tableau and compares its bytes to the
historical path.

Existing cases retain their recorded refinement IDs. Advection reports an empty refinement list
until its live driver binding is independently accepted and catalogued.

## Affected pins

| Path | Active checks | Proposed change |
| --- | --- | --- |
| `FV1DUnifiedDriver.lean` | E1E, MD-BURGERS-2D | Build all `Physics` values through one constructor and obtain radius from the shared face reduction. |
| `FV1DDriverStages.lean` | E1E | Remove the standalone schedule and observe each FE input through the fallible shared tableau. |
| `CaseFile/Schema.lean` | E1E | Decode `model.name = "advection"`, a finite scalar `model.velocity`, and scalar initial and exact expressions. |
| `CaseFile/Sample.lean` | E1E | Use the accepted scalar sampling and finite-value checks for advection. |
| `CaseFile.lean` | E1E | Record the advection name and velocity word in resolved case provenance. |

E1E also records the baseline of `FVMain.lean`, `RunOutput.lean` and `CaseFile/Mesh.lean`.
The accepted verifier already permits changes to the first two. `CaseFile/Mesh.lean` keeps its
current digest because advection uses the accepted grading and width resolution.
E1I-M checks its accepted driver path hashes by historical revision. Its replay remains a gate.
The MD-BURGERS-2D change is limited to the active 1D driver pin. Its remaining audited source
pins continue to use their existing hashes and published revision.

The implementation record will identify the approved source revision and digests for the named
active replacements. The verifier will continue to check the original blobs against the original
reviewed revisions and check the active files against the amended digests. Freeze review records a disposition for
each of the E1E and MD-BURGERS-2D scopes on the exact proposal head. Integration then receives a
separate review of the concrete changes and the replay evidence. The accepted result
maps, theorem signatures, raw type pins, checker source pins and archived replay artifacts retain
their revision and meaning. The amendment applies to the live dispatch bindings of these specific
results. Existing schemes retain their accepted certification support, and advection uses the
ordinary native path.

## Required acceptance evidence

1. The live Burgers and Euler dispatch witnesses identify the legacy-profile FE and SSP
   results. `observedStep_eq_legacy` identifies the stage inputs and short-circuit order.
   Inject a later FE input failure and prove the executor returns it before evaluating that FE
   stage or blending its result.
2. Compare the frozen U1 baseline `ab7976a057b94e028db196fe02139593192d35e3` and the candidate
   as separately built binaries on the same runner, using the same working directory, inputs,
   output path, and `CFDLEAN_REVISION`. Record the runner, binary digests, source revisions,
   exact invocations, and the comparison of exit status, stdout, stderr, output set and file bytes.
   Cover the case list, selector matrix, explicit equal widths, all accepted native failure controls,
   the later-stage CFL stop with saved partial output, and the E1I-M and E1E replays. Run the
   existing MD-BURGERS-2D and native 2D controls, comparing the legacy and candidate output
   bytes for the `FV2Main.lean` and `FV2Burgers.lean` importers of the amended driver.
3. Exercise new advection for both velocity signs and zero speed. Include the independent exact
   periodic translation oracle, constant-state runs, and the full mesh, reconstruction and time
   selector coverage from U1. Compare time plans for equal-magnitude positive and negative
   velocities and verify that both use `|a|` from the shared face reduction. Exercise the
   frozen zero-speed behavior.
