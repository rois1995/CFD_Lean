# Upgrade to CFD_Lean v0.3

Use the [case file](case-files.md) as the simulation interface. Its JSON holds
the numerical method, mesh, timesteps and output settings. Build all three
command-line entry points to check a case and run it.

```sh
lake build fv1d fv2d caseCheck
.lake/build/bin/caseCheck cases/hll-burgers-line.json --cells 8
.lake/build/bin/fv1d --case cases/hll-burgers-line.json --cells 8 --output runs/hll-line
.lake/build/bin/fv2d --case cases/hll-burgers-periodic-grid.json --cells 8 --output runs/hll-grid
.lake/build/bin/fv2d --case cases/hll-burgers-indexed-triangles.json --output runs/hll-triangles
```

Choose fresh output directories for each run. The release executable is
`fv1d` for Linux x86-64. Build `fv2d` and `caseCheck` from the tagged source
with the repository's [pinned Lean toolchain](../../lean-toolchain).

## Select a numerical path

| Path | Selection | Supported mesh and stepping |
| --- | --- | --- |
| First-order Burgers HLL | `scheme.flux: "hll"` and `scheme.reconstruction: "first-order"` | Periodic line and generated periodic 2D with FE, SSPRK2 or SSPRK3. Indexed 2D with prescribed exterior values, fixed `dt` and FE. |
| First-order indexed Burgers Rusanov | Omit `scheme.flux` or set it to `"rusanov"` | Indexed 2D with prescribed exterior values, fixed `dt` and FE. |
| Guarded Burgers MUSCL | A supported limiter and `scheme.invariant_domain` with `mode: "check"` and finite ordered bounds | Uniform periodic line or zero-shear Cartesian mesh. Rusanov with FE, SSPRK2 or SSPRK3. |
| Guarded Burgers WENO-JS5 | `scheme.reconstruction: "weno-js5"` and `scheme.invariant_domain` with `mode: "scale"` and finite ordered bounds | Same meshes and integrators as guarded MUSCL. |
| Guarded Euler MUSCL or WENO-JS5 | `scheme.invariant_domain: {"mode":"check"}` and a supported reconstruction | Same meshes and integrators. The selected conserved samples require strictly positive density and pressure. |

On the guarded Burgers WENO path, the bounds must contain the initial
cell means. One factor per cell scales the reconstructed samples about
their cell mean. For the supported MUSCL limiters and details of the
Euler checks, see [reconstructed invariant domains](case-files.md#reconstructed-invariant-domains).

HLL sums the selected area-weighted rates over face occurrences of each
cell and divides by the cell measure. The reconstructed guard computes a
rate for each subcell from its external and auxiliary occurrences and
divides by its weighted volume. The driver plans with the largest
normalized rate and checks the rate again at each Forward Euler input.
CFL-controlled runs on these paths require
`0 < cfl ≤ cfl_max ≤ 1`. For fixed-step indexed Burgers, the guard checks
the unit CFL bound on each explicit step. Re-evaluate the timestep when
switching fluxes. The HLL normalization can give twice the legacy
maximum-face CFL on a uniform periodic line at the same timestep.
[Flux selection](case-files.md#burgers-flux-selection) · [Timestep rules](time-integrator.md)

To try the reconstructed guard on a small case, copy
[`burgers-sine.json`](../../cases/burgers-sine.json) and replace its
`scheme` and `time` objects with these values.

```json
{
  "scheme": {
    "reconstruction": "weno-js5",
    "invariant_domain": {"mode": "scale", "bounds": [-0.5, 1.5]}
  },
  "time": {
    "integrator": "ssprk3",
    "policy": "fixed",
    "steps": 2,
    "cfl": 0.08,
    "cfl_max": 1
  }
}
```

Run it with `fv1d --case FILE --cells 16 --output runs/guarded-weno`.
A stop identifies the failing stage and, where applicable, the cell and
sample. A stopped run can contain partial snapshots. A completed saved
run writes `run.json`. [Saved run format](run-output.md)

## Compatibility and guarantees

- Case schema 1 remains the interface for `fv1d`. Case schema 2 covers
  periodic and indexed `fv2d` inputs. Use `--cells` only with case geometries
  that support resolution overrides. The [case-file guide](case-files.md)
  lists the permitted CLI overrides and time settings.
- Burgers keeps Rusanov when `scheme.flux` is omitted. Existing reconstruction
  paths use their usual execution route when `scheme.invariant_domain` is
  absent. The HLLX implementation replay compared 39 historical cases
  byte for byte with their original grids and snapshot cadence.
  [HLLX replay and scope](../../reviews/CONTRACTS/BLK-HLLX-Acceptance.md)
- The saved-run format remains version 1. Consumers should allow optional
  metadata from other drivers and distinguish the outer `format_version`
  from the embedded case and certificate `schema_version` fields.
  Read [the manifest guide](manifest-schema.md) before extending a consumer.
- `exact_real_refinement` identifies conditional results over ℝ. The new
  HLLX and guarded reconstruction paths report Float certification as
  unavailable. Existing qualified machine checkers retain the scope
  described in their own evidence. [Composable guarantees](../concepts/composable-guarantees.md)
- WENO reuses selected traces and rates within a stage where the CFL and
  transfer consume the same field. Geometry-dependent setup belongs to
  the mesh it was computed from. Rebuild such data when connectivity,
  coordinates, areas or volumes change. Tables of converted numeric
  literals depend on the arithmetic backend. [Lean performance guide](../LEAN_PERFORMANCE.md)

## Extend the shared method

Add capabilities at the [block interfaces](block-extensions.md) and
compose the new part with the existing mesh traversal, reconstruction,
scatter, tableau and output. Start from the
[interactive module and capability graphs](../graphs.md) to find the
implementation and its accepted evidence.
