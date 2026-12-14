# Upgrade to CFD_Lean v0.3

For upgrades from v0.2.0, keep using the [case file](case-files.md) as the
simulation interface. Its JSON holds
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
| First-order Burgers HLL | `scheme.flux: "hll"` and `scheme.reconstruction: "first-order"` | Periodic line and generated periodic 2D with FE, SSPRK2 or SSPRK3. Indexed 2D with prescribed exterior values and FE. Use explicit fixed `dt` or a fixed or adaptive CFL schedule. |
| First-order indexed Burgers Rusanov | Omit `scheme.flux` or set it to `"rusanov"` | Indexed 2D with prescribed exterior values and FE. Use explicit fixed `dt` or a fixed or adaptive CFL schedule. |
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
`0 < cfl ≤ cfl_max ≤ 1`. Indexed Burgers cases with explicit `dt` check
the unit CFL bound at each step. Re-evaluate the timestep when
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

Run it with `.lake/build/bin/fv1d --case FILE --cells 16 --output runs/guarded-weno`.
A stop identifies the failing stage and, where applicable, the cell and
sample. A stopped run can contain partial snapshots. A completed saved
run writes `run.json`. [Saved run format](run-output.md)

## Compatibility and guarantees

- Case schema 1 remains the interface for `fv1d`. Case schema 2 covers
  periodic and indexed `fv2d` inputs. Use `--cells` only with case geometries
  that support resolution overrides. The [case-file guide](case-files.md)
  lists the permitted CLI overrides and time settings. The migration
  from legacy solver flags to `--case` predates v0.2.0. Use the
  [driver amendment](../../specifications/FV1D-driver-amendment-3.md) to
  translate old invocations.
- Burgers selects Rusanov when `scheme.flux` is omitted. The HLLX
  implementation replay matched the compared outputs byte for byte for
  its 39 named historical cases, with each case's own snapshot cadence.
  [HLLX acceptance and replay baseline](../../reviews/CONTRACTS/BLK-HLLX-Acceptance.md)
- Enable reconstructed invariant-domain checks explicitly through
  `scheme.invariant_domain`. The BLK-HO acceptance records its own native
  replay, including the default configurations and the reconstructed paths.
  [BLK-HO acceptance](../../reviews/CONTRACTS/BLK-HO-Acceptance.md)
- The saved-run format remains version 1. Consumers should allow optional
  metadata from other drivers and distinguish the outer `format_version`
  from the embedded case and certificate `schema_version` fields.
  Read [the manifest guide](manifest-schema.md) before extending a consumer.
- `exact_real_refinement` identifies conditional results over ℝ. The new
  HLLX and guarded reconstruction paths report Float certification as
  unavailable. Existing qualified machine checkers retain the scope
  described in their own evidence. [Composable guarantees](../concepts/composable-guarantees.md)
- Lean contributors using retired internal array steppers or checker
  implementations can follow the live successors and archived bindings in
  the [C3 migration audit](../../reviews/CONTRACTS/C3-Closure-Audit.md#retirement-inventory).
  For the Burgers E0 shared implementation, use [`BurgersE0SharedVerify`](../../CFDLean/Verification/BurgersE0SharedVerify.lean)
  and its [active comparator configuration](../../Challenges/BurgersE0Shared.comparator.json).

## Request run-specific machine evidence

For an eligible `fv1d` case, pass `--guarantees REQUEST.json` with
`--output DIR`. The [request decoder](../../CFDLean/Exec/FV/Contracts/GuaranteeRequest.lean)
defines request schema version 1 and the accepted method options. The
manifest records the request, executable hash and each method's result.
Eligibility depends on the selected blocks and, for methods requiring it,
the qualification record for that executable. See the
[run evidence guide](run-output.md#a-priori-evidence-for-first-order-burgers).
The periodic and indexed `fv2d` entry points use case files and their
native diagnostics.

## Extend the shared method

Add capabilities at the [block interfaces](block-extensions.md) and
compose the new part with the existing mesh traversal, reconstruction,
scatter, tableau and output. Start from the
[interactive module and capability graphs](../graphs.md) to find the
implementation and its accepted evidence.
