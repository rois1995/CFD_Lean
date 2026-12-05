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
case provenance and reproducible replay. The case decoder supplies the physical velocity and
numerical options. The driver takes its planning and checked-stage speed from `Model.speed`
reduced over shared face traces, with the frozen error and tie order. The Euler compatibility
instance supplies the native endpoint speed with `Float.maximum`, as the former driver does.

## Affected pins

| Path | Active checks | Proposed change |
| --- | --- | --- |
| `FV1DUnifiedDriver.lean` | E1E, MD-BURGERS-2D | Select the shared profiled Burgers/Euler update, canonical advection, and the shared face-speed reduction. |
| `FV1DDriverStages.lean` | E1E | Observe the input to each FE instruction of the shared tableau in the existing order and with the existing failure propagation. |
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

1. Lean witnesses for Burgers and Euler connect the actual live dispatch to the profiled legacy
   FE and SSP results and relate the observed stage inputs to the previous native order. Control
   a failure at a later FE input and show the executor returns that failure before taking that FE
   stage or blending its result.
2. Compare the frozen U1 baseline `ab7976a057b94e028db196fe02139593192d35e3` and the candidate
   as separately built binaries on the same runner, using the same working directory, inputs,
   output path, and `CFDLEAN_REVISION`. Record the runner, binary digests, source revisions,
   exact invocations, and the comparison of exit status, stdout, stderr, output set and file bytes.
   Cover the case list, selector matrix, explicit equal widths, all accepted native failure controls,
   the later-stage CFL stop with saved partial output, and the E1I-M and E1E replays. Run the
   existing MD-BURGERS-2D and native 2D regression controls on the candidate.
3. Exercise new advection for both velocity signs and zero speed. Include the independent exact
   periodic translation oracle, constant-state runs, and the full mesh, reconstruction and time
   selector coverage from U1. Preserve the frozen CFL planning and zero-speed behavior.
