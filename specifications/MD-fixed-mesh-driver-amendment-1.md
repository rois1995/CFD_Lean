# Fixed-mesh fv2d driver amendment 1 — indexed 2D case files

This amends the native driver obligations of [E2](MD-euler-fv2d-proposal.md) and
[MD-scalar-array](MD-scalar-array-proposal.md). The amendment and its implementation share a PR,
following [PR #135](https://github.com/rois1995/CFD_Lean/pull/135) and
[PR #137](https://github.com/rois1995/CFD_Lean/pull/137). Independent implementation acceptance follows.

```text
fv2d --case FILE [--snapshot-every K] [--dump] [--output DIR]
```

| Frozen fixture | Replacement case |
| --- | --- |
| Scalar on unequal triangles | [fixed-scalar-triangles.json](../cases/fixed-scalar-triangles.json) |
| Scalar on the oblique-flow patch | [fixed-scalar-patch.json](../cases/fixed-scalar-patch.json) |
| Euler on unequal triangles | [fixed-euler-triangles.json](../cases/fixed-euler-triangles.json) |
| Euler on the uniform patch | [fixed-euler-patch.json](../cases/fixed-euler-patch.json) |

Retired `--model` and `--mesh triangles|patch` invocations name the replacement case. Omitting the old mesh
selected triangles. Each replacement case takes one Forward Euler step of length `1/8`.

## Indexed schema and validation

Schema version 2 adds [`mesh.kind: "indexed-2d"`](../docs/guides/case-files.md#indexed-2d-schema-version-2).
The ordered arrays give cells with volumes and output vertices, interior faces with zero-based owner and
neighbour indices and an oriented area vector, and boundary faces with an owner, outward area vector and
optional name. The in-memory records go through the existing `decode?`, which checks valid volumes, in-range
indices and distinct interior owners and neighbours. The reader checks finite values and output centers.
Cell closure and agreement between polygons and face records are outside these checks. Output centers are
arithmetic means of the vertices, preserving the previous coordinates.

Use first-order reconstruction with advection and a prescribed scalar exterior value per boundary record,
or Euler and copy-owner exterior states. Read one scalar mean or one Euler primitive state per cell.
The Euler initial density and represented pressure must be positive, and gamma must exceed 1.
For the fixtures, pressure 5 or 10 with gamma 2 gives conserved states `(2,2,-2,7)` or `(4,4,-4,14)` exactly.
Invalid values, indices and counts report their JSON paths.

Indexed meshes require `time.integrator: "fe"`, `time.policy: "fixed"`, a finite positive `time.dt` and
`time.steps` from zero through `10^9`. Zero steps validate and save the initial state at time zero. Each step
uses the same face loop, and copy-owner takes the owner state at that step's input. The driver checks updated
states for finite values and, for Euler, positive density and pressure. It applies no CFL check. Explicit
`time.dt` is exclusive to indexed meshes. An invalid updated state stops the run and reports the step and cell.
A stopped run can leave partial output without a completion manifest.

## Binary64 acceptance

- The [native regression](../scripts/test_fv2d.py) checks the exact rational controls, unchanged stdout SHA-256
  pins for all four dumps, and the same three amount lines with and without `--dump`. It also checks the retired
  flag messages, the exact-rational boundary rates and amounts after two Euler triangle steps, and the partial
  output from a stopped Euler run.
- The [bitwise replay](../benchmarks/FV2DIndexedCaseReplay.lean) checks ordered decoded volumes, faces, boundaries,
  model parameters, timestep, initial states and exterior states against the Lean fixtures and former driver inputs.
- The four `--output` manifests match the [baseline](../benchmarks/fv2d/indexed-case-output-baseline.json) with
  the same build revision and options except for `arguments`, where `--model MODEL --mesh MESH` becomes
  `--case FILE`. Mesh CSV, diagnostics and snapshots match byte for byte.
  For compatibility, the current manifest stores the optional case `mesh.name` in `mesh.kind` and uses
  `"fixed-benchmark-step"` for all indexed runs. A future manifest version can use
  `mesh.kind: "indexed-2d"`, keep `mesh.name` separate and report `timestep_policy: "fixed"`.
- [`caseCheck` tests](../scripts/test_case_file.py) check cell counts, volume, face and boundary records,
  and initial and exterior state words and hashes, as well as schema rejection paths and rejection of `--time`.
- Integration CI runs the replay and native and verifier suites. Hosted evidence is recorded for the candidate
  before independent acceptance.

The accepted kernels, claims, bindings, raw types, E1* baselines, `FixedMeshFixtures.lean`, and
`FixedEulerControl.lean` retain their existing scope and pins. Historical references and verdicts retain their
recorded invocations. Periodic `fv2d` and `fv1d` keep their accepted behavior.
