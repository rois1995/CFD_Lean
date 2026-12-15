# Saved finite-volume runs

```sh
CFDLEAN_REVISION="$(git rev-parse HEAD)" lake exe fv1d --case cases/euler-density-wave.json \
  --output runs/wave --snapshot-every 10
lake exe fv2d --case cases/fixed-euler-triangles.json --output runs/triangles
```

Choose a new run directory. The drivers create its parents as needed and reject an existing directory. The existing
console report and optional `--dump` are available with or without saved output. Snapshots use solver steps, with
the actual physical time in each row. The default cadence is one step. Step zero and the completed final step are
always written. Diagnostics are written at every step.

## Format version 1

For changes to these fields or to optional certificate payloads, follow the [manifest schema guide](manifest-schema.md).

- `run.json` marks a completed run. It records the executable, model, flux, reconstruction, limiter, time integrator,
  timestep policy, parameters, mesh, component names, snapshot cadence and time range. The arguments record the command options used to configure the run. `fv1d` records the case file in the `case` object
  ([case files](#case-files)). Set
  `CFDLEAN_REVISION` to the revision used to build the executable when known. Otherwise `revision` is null.
- `mesh.csv` lists zero-based stable cell IDs in solver order, centroid coordinates `x,y`, and cell `measure`.
  The 1D interval is centered at `x` and has length `measure`. The optional `vertices` column contains ordered
  `x y` pairs joined with `|` for the native 2D fixtures.
- `snapshots/solution_000000.csv` and subsequent step-numbered files contain `step,time,cell_id,x,y,measure`
  followed by the component columns listed in the manifest. Euler stores density, momentum density and total
  energy density. A case with an exact solution also includes
  `reference.csv` with the same schema and the reference sampled at the final recorded time.
- `diagnostics.csv` records timestep and CFL information alongside the volume-weighted integrals, drift from the
  initial integrals and component extrema. In `fv1d`, `cfl_used` is the maximum of
  `dt * s(v) / h` over the step's FE inputs. An empty value indicates an unavailable diagnostic.
  The 2D final row also gives the realized outward boundary rate for each component.

CSV numeric values use decimal output suitable for round-tripping finite binary64 values, with signed zeros
serialized as zero. File ordering is deterministic for a given run and provenance. An interrupted run may leave
partial files in its directory. Use the manifest as the completion marker.

The files describe native `Float` runs. Exact-real refinement theorems and their assumptions live in the
mathematical and refinement layers. Native output and its diagnostics are binary64 observations.


## Unified `fv1d` manifests

The [unified timestep interface](time-integrator.md#choose-a-timestep-in-fv1d) uses the same
format version as the [driver amendment](../../specifications/FV1D-driver-amendment-3.md) describes. `time_integrator` is `forward-euler`, `ssprk2` or `ssprk3`, and
`timestep_policy` is `fixed-to-final-time`, `fixed-steps` or `adaptive-clipped`.
The `parameters` object records the planning CFL `cfl`, the stage stop threshold `cfl_max`, the target `final_time` (null for fixed steps),
`steps_planned` (null for adaptive), `reconstruction`, `limiter` and `weno_epsilon`.
Fields for an unused limiter or WENO regularization are null. The top-level `final_time`
records the actual completed time. The existing `cfl_limit` manifest and CSV fields retain the planning CFL.

- `run_summary.max_stage_cfl` is the maximum effective CFL over all FE inputs in the completed run.
- `run_summary.stage_cfl_above_planned` counts FE inputs with `NU * (1 + 1e-12) < nu_eff ≤ NUMAX`.

Both fields are zero for an initial-state run. When the count is positive, the driver writes one stderr warning at
completion, with or without `--output`. The stdout format and `diagnostics.csv` columns stay the same.

`exact_real_refinement` names the accepted results from the
[FV1D-U coverage table](../../specifications/FV1D-unified-proposal.md), including `U-I`
for dispatch. Those IDs identify the applicable exact-real theorems under their stated
hypotheses. Native diagnostics remain empirical binary64 observations.

A stage CFL or Euler admissibility stop preserves the diagnostics and snapshots
already written and leaves the directory without a completion manifest. Positive-step
unified runs are eligible for the existing E1 and E1S checkers only for fixed,
implicit-uniform, first-order Burgers SSPRK3. Either fixed policy is eligible.

## Case files

```sh
lake exe fv1d --case cases/euler-density-wave.json --cells 160 --output runs/wave --snapshot-every 10
```

`fv1d --case FILE` runs a [case file](case-files.md) through the unified interface. Its manifest adds a top-level
`case` object, and the run format stays version 1:

- `schema_version` (1), `path` as given on the command line, `sha256` of the raw file bytes and `content`, the parsed
  JSON of the file.
- `overrides`: `cells` and `snapshot_every` from the command line, or null.
- `resolved`: `cells`, `grading` (`uniform`, `geometric`, `widths` or `map`), `seam_ratio`, `initial_sampling`,
  `exact_sampling` (null without an exact solution), `widths_words_sha256` and `initial_state_words_sha256`.

The two word hashes are SHA-256 digests of compact JSON arrays (no whitespace) of decimal strings of unsigned binary64
words. The widths are in cell order. The initial state is in component-major order: every cell of the first component,
then every cell of the next (`initial_state_word_order`). Both can be recomputed from `mesh.csv` and snapshot step 0,
whose decimals round-trip to the same words.

`parameters.initial_condition` holds the field expressions, the sampling and the constants as strings, plus `gamma`
for Euler. `parameters.gamma` records γ for Euler. `mesh.kind` is `uniform` for uniform grading and `case-<grading>`
otherwise. With an exact solution, the run writes `reference.csv`, sampled at the actual final time.

Expression evaluation, mesh resolution and sampling are trusted driver code outside the proofs. A `gauss` or
`composite` sample approximates the cell mean by quadrature. The time steps go through the accepted
`burgersStep` and `eulerStep` dispatch with the usual stage checks.

## E1 evidence for the first Burgers stage

```sh
CFDLEAN_REVISION="$(git rev-parse HEAD)" lake exe fv1d --case cases/burgers-sine-e1.json \
  --output runs/burgers-e1 --e1-budget 1/1000000000000
```

Use a clean executable built from the declared full Git commit. The E1 option takes a nonnegative
rational `NUM/DEN` with positive denominator, requires `--output`, and uses `sha256sum` on the
certified path. The driver records the supplied build revision and hashes its actual executable.

The optional `certification` object extends run format 1 and has its own `schema_version` of 1.
Existing run files lack this object and carry no E1 evidence. New files report `ordinary-native`
for eligible runs without a budget, `out-of-scope` for other configurations, or `accepted` and
`rejected` for a completed E1 comparison. A rejected comparison leaves the native simulation
and its snapshots available. A status of `accepted` covers stage 1 of step 1 on the implicit
uniform, first-order Burgers path. The stage is used in the SSPRK3 update. The manifest records
`native_execution: assumed-faithful` alongside the checker decision and explicit trust assumptions.

For replay, interpret the input, output, `dx` and `dt` word strings as unsigned 64-bit decimal
integers and recover their binary64 values. The input hash covers the compact JSON array of input
word strings, with no whitespace or trailing newline. Evaluate the pinned E1 checker with the
recorded rational budget. Initialization, timestep selection, the other stages, SSPRK3 composition,
driver operations and the trajectory are outside the recorded bound. With `--case`, initialization is a case file
evaluated by trusted driver code, so only the source of the input words changes. Discretization error is
outside E1. [E1 contract and proof map](../../references/E1.md)

## E1S evidence for the Burgers SSPRK3 trajectory

```sh
CFDLEAN_REVISION="$(git rev-parse HEAD)" lake exe fv1d --case cases/burgers-sine-e1s.json \
  --output runs/burgers-e1s --e1s-budget 1/1000000000000
```

Use a clean build from the stated full commit. The rational supplied to `--e1s-budget`
is used for all five local comparisons at every step. The implicit uniform first-order
Burgers path is eligible. Certification requires an explicit CFL of `0.25` or less.
Choose a value below `0.25` for margin, since the checker applies `4 A dt ≤ dx` to the
actual represented values.

The driver sets the box radius to `A = max |u0|`, the maximum absolute initial cell
value. Machine rounding at the extremes can push an observed stage outside `[−A, A]`.
The checker then rejects trajectory certification and the native output remains available.

The optional versioned `trajectory_certification` object records all stage words,
three Euler and two affine budgets per step, provenance and the checker result.
An accepted trace contains weighted L¹ and per-cell bounds at every prefix, including
prefix zero. The existing `certification` object can still carry the original one-stage
E1 evidence independently. The saved native run remains available if the requested
trajectory comparison is rejected or outside scope.

The reference trajectory uses exact-real SSPRK3 at the recorded represented timesteps
and starts from the recorded represented initial state. Native interpretation assumes
faithful compiled kernel and checker execution, faithful binary64 word recovery,
and accurate claimed build provenance. Initialization, timestep selection, driver
logic, diagnostics and discretization error are outside the bound. A case file changes
only where the initial words come from.
[E1S proof map](../../references/E1S.md)

## E1I-M evidence for uniform Burgers MUSCL

Pass both `--e1i-budget NUM/DEN` and `--e1i-width NUM/DEN` with `--output` on
`fv1d --case FILE`. Set `CFDLEAN_REVISION` to the full executable build commit for in-scope
requests. The existing E1 and E1S flags may be used independently in the same invocation.

The version-1 manifest includes an `interval_trajectory_certification` object for the
request. It records the scope, executable provenance, decoded word trace, precision 80,
and both budgets. Each accepted prefix bounds every native cell against the exact-real
discrete trajectory at the represented inputs. The final summaries give the largest width
and arithmetic discrepancy bound across the run.

The scope is uniform periodic Burgers MUSCL with any E0c limiter and FE, SSPRK2 or SSPRK3.
An undecided guard, excessive width or discrepancy, or another checker failure yields an
explicit rejection and prefix. Unsupported cases record an out-of-scope reason. An in-scope run near the resource
limits can spend minutes in the post-run certificate, as observed on the hosted van Albada
SSPRK3 benchmark.
[Proof and replay map](../../references/E1I-M.md)

## E1E evidence for uniform first-order Euler

Supply `--e1e-budget NUM/DEN` and `--e1e-width NUM/DEN` together with `--output` on
`fv1d --case FILE`. E1E checks uniform periodic first-order Euler with FE or SSPRK3.
Fixed-step, fixed-final-time and adaptive runs can carry the certificate. Set
`CFDLEAN_REVISION` to the full build revision for an in-scope request.

The `euler_interval_trajectory_certification` entry in `run.json` includes the
decoded parameter words, all executed timesteps and successor words, provenance,
budgets, and the final outcome. On acceptance it gives the largest component
enclosure width and arithmetic discrepancy bound. Every audited stage must meet
the `2^-24` density and pressure floors throughout the enclosure. A zero-step run
records `resource-limit` at prefix zero. An audited state that fails the floor
records `invalid-parameters` at the failing positive prefix. The floors are absolute
thresholds in the case's units, so rescaling the case can change the audit outcome.
With width budget `2^-48` and discrepancy budget `2^-38`, the measured density-wave
fixture at CFL 0.5 rejected with `width-budget` at prefix 19 for FE and 11 for SSPRK3.
These horizons apply to that fixture.
[Proof and replay map](../../references/E1E.md) · [Hosted measurements](../../reviews/E1E/Acceptance.md)

## A priori evidence for first-order Burgers

Use the `a-priori` method in the guarantees request for periodic Burgers with
first-order reconstruction, Rusanov transfer and an implicit uniform mesh.
The requested integrator selects the Forward Euler or SSPRK3 checker. The
method checks the decoded amplitude, timestep cap, maximum steps and error
budget against the saved native observations. An accepted row certifies a
weighted-L1 error bound against the exact discrete trajectory.

The SSPRK3 checker requires its own qualification of the installed `fv1d`
executable. The installer uses `/usr/share/cfdlean/fp3-qualified/<sha256>.json`
for the reviewed record tied to that executable, the scientific revision and
the SSPRK3 checker theorem. An unqualified binary can still run the solver and
reports `native-qualification-unavailable` for this method. The build fixture
replays the native path in an isolated namespace. The release workflow packages
the tested binary and its matching record for review alongside the source,
compiler, linker, disassembly and replay evidence. The distribution authority
installs the authenticated record only alongside the matching binary after that
review. The [qualified release runbook](qualified-release.md) covers the signed bundle, all three runtime records and administrative withdrawal. The [capture record](../../reviews/CONTRACTS/FP3-Run-Capture.md) explains
the trust assumptions for the shared mesh width, callback and stored trace.
The [FP3 development acceptance](../../reviews/CONTRACTS/FP3-RUN-Acceptance.md)
links the exact tested executable, comparator reports and artifact digests.

See the [SSPRK3 run contract](../../specifications/CONTRACTS-FP3-run-amendment-proposal.md)
for the supported request, guard order and argument for the error bound.

## Weighted binary64 evidence for high-order Burgers

The optional `burgers-high-order-weighted-l1` method checks the arithmetic
error for periodic Burgers with implicit uniform widths, Rusanov flux, van
Leer MUSCL or WENO-JS5, and SSPRK3. It follows the real shared discretization
from the exact decoded initial words with the saved timestep words. Each step
records five reconstructed native output slots, the final slot bound and the
weighted L1 discrepancy limit. The record covers arithmetic error against
these same discrete inputs and timesteps.

Use a schema-version 1 guarantees file with the following entry for MUSCL.
Use `precision: 1024` for WENO-JS5. The precision selects the dyadic grid
for enclosure arithmetic. Both variants compare binary64 words.

```json
{
  "schema_version": 1,
  "methods": {
    "burgers-high-order-weighted-l1": {
      "precision": 96,
      "width_budget": "1/274877906944",
      "weighted_l1_budget": "1/274877906944",
      "max_steps": 128
    }
  }
}
```

From the source checkout that built `fv1d`, run the command below. In an
installed package, set `CFDLEAN_REVISION` to its full build commit instead.

```sh
CFDLEAN_REVISION="$(git rev-parse HEAD)" .lake/build/bin/fv1d \
  --case CASE.json --output OUT --guarantees REQUEST.json
```

The checker supports 6 to 64 cells and a requested limit of 1 to 128 steps.
Find the result under `guarantees.results.burgers-high-order-weighted-l1` in
`OUT/run.json`. The exact rational CFL guard uses decoded values and requires
`dt × radius / width ≤ 1/2` at each Euler input. A completed simulation
can therefore report a certificate refusal with the first failing prefix
and slot. A driver stop follows the ordinary exit and output behavior.

Certification requires an administrator-installed qualification record for
the method and executable digest under
`/usr/share/cfdlean/ho-binary64-qualified/`, in the
`burgers-muscl-vanleer-ssprk3` or `burgers-weno-js5-ssprk3` subdirectory.
Without it the method reports `native-qualification-unavailable`. The
hosted replay builds a separate fixture record in a mount namespace.

## Plot snapshots, compare runs and export polygons

```sh
python3 tools/plot_run.py runs/wave --time 0 --time 0.125 --variable density
python3 tools/plot_run.py runs/wave --step 0 --step 10 --variable density
python3 tools/plot_run.py runs/wave --frames runs/wave-frames --variable pressure
python3 tools/plot_run.py runs/wave --diagnostic drift_density
lake exe fv1d --case cases/euler-density-wave.json --cells 160 --output runs/wave-fine --snapshot-every 10
python3 tools/plot_run.py runs/wave --compare runs/wave-fine --variable velocity --save comparison.svg
python3 tools/export_vtk.py runs/triangles --save triangles.vtk
```

The tools use only Python's standard library. Open the SVG files in a browser. Spatial plots show piecewise
constant cell means. `--time` selects the nearest saved snapshot, and `--step` selects an exact saved index.
Both can be repeated to overlay profiles. The legend shows the actual time of each snapshot. With no selector,
the plot uses the final snapshot. The frame sequence contains one SVG per saved step.
Each frame labels physical time and uses its own axis range. Use the diagnostic column names from
`diagnostics.csv` to plot the full time history.

Euler plots derive velocity, transverse velocity, speed or pressure from the saved conservative variables and
manifest γ. Open the legacy ASCII VTK file in a VTK-compatible viewer. The exporter uses saved polygons and
writes the conservative components as cell data.

## Convergence study of your own case

Build the solver and its case validator, then sweep a JSON case over multiple resolutions.

```sh
lake build fv1d caseCheck
python3 tools/convergence.py runs/wave-exact --case cases/euler-density-wave.json \
  --reference exact --resolutions 16,32,64 --revision "$(git rev-parse HEAD)"
python3 tools/convergence.py runs/shock-self --case cases/euler-shock-tube-adaptive.json \
  --reference self --resolutions 16,32,64
python3 tools/convergence.py runs/burgers-study --case cases/burgers-sine-characteristics.json \
  --reference burgers-characteristics --resolutions 20,40,80,160
```

The study takes every numerical setting from the case. Use `time.final_time` so every resolution reaches the
same time. Fixed `widths` grading fixes the cell count and cannot be swept. `--solver PATH` uses the
`caseCheck` executable beside that solver. The validator checks the case at the first resolution, and
`fv1d` validates each run independently.

- `exact` is the default when the case declares an `exact_solution`. Each final snapshot is compared with its
  own `reference.csv`, using the case's declared sampling. Uniform, map and geometric meshes are supported.
  The observed order is `log(E_coarse / E_fine) / log(h_coarse / h_fine)`, where `h` is the largest cell width.
- `burgers-characteristics` compares with pre-shock characteristic cell averages for a Burgers case whose
  `initial_condition.u` is `0.5 + sin(2*pi*x)` and whose `time.final_time` is below `1/(2*pi)`.
  The characteristic map is `x = a + t u0(a)`. The reference integrates `u0(a) (1 + t u0'(a))` between
  the characteristic feet of each cell. The observed orders use the same formula as exact mode.
- `self` is the default without an exact solution and is available for cases with one. Use uniform or map
  grading and resolutions that double, for example `16,32,64`. Each pair of fine cells is averaged using
  their widths and compared with its coarse cell. The row at `N` measures the difference between `N` and
  `2N`. The order on the next row is `log2(e_N / e_2N)`. The finest run supplies the reference for the
  last comparison. Two levels give a single self-convergence difference. An order requires three or more levels.

The table reports L1 (width-weighted mean absolute difference), L2 (width-weighted root mean square), Linf
(largest absolute cell difference), and L1 order for each component. The table's `N` is the run's resolution in
exact and characteristic modes and the coarse resolution of each pair in self mode. `convergence.csv` and `convergence.json`
also report L2 and Linf orders. An unavailable order is blank in CSV and null in JSON.

Case runs are saved in `N<N>` directories. The report records the case path, SHA-256, embedded JSON, reference
mode, solver hash, and each resolution's argv, revision, `cfl_max` and stage CFL summary. A solver stop ends
the study at that resolution and prints the driver error. If a completed run exceeded its planning CFL, the
table is followed by a note pointing to the stage summaries.

These orders are empirical binary64 measurements. A convergence theorem requires separate hypotheses and a proof.

## Periodic scalar advection in fv2d

```sh
CFDLEAN_REVISION="$(git rev-parse HEAD)" lake exe fv2d --case cases/advection2d-sine-cosine-sheared-bj.json \
  --cells 32 --output runs/sheared --snapshot-every 20
python3 tools/export_vtk.py runs/sheared
python3 tools/periodic_convergence.py runs/periodic-study --case cases/advection2d-sine-cosine-sheared-bj.json \
  --resolutions 16,32,64,128 --revision "$(git rev-parse HEAD)"
```

The [version 2 case](case-files.md#periodic-2d-schema-version-2) supplies the velocity, shear, sampling, scheme
and time policy. The manifest uses the same `case` provenance layout as `fv1d`. Its resolved geometry records
logical widths and hashes of centre and vertex words. `mesh.n` is the per-direction count, `mesh.cells` is
the total, and `mesh.edge_scale` is `sqrt(1+s²)/N`. Saved polygons are the canonical lifts of the periodic mesh.
The parameters record velocity, planning and stop CFLs, and the planned target time or step count.

A declared exact solution is sampled into `reference.csv` at completion, and stdout reports the area-weighted
L1 error. The convergence tool requires that exact solution and a common `time.final_time`. It reports area-weighted
L1 and maximum errors and the observed orders using `mesh.edge_scale`. These are empirical binary64 measurements.
[Case-file study](../../reviews/MD-MUSCL-X/Driver_Case_Study.md) ·
[Driver amendment](../../specifications/MD-muscl-exec-driver-amendment-1.md)

Every `fv2d --case` run rejects arguments beginning with `--e1-`, `--e1s-`, `--e1i-` or `--e1e-`
before it creates output.

The triangles and patch fixture commands remain available for the frozen single-step scalar and Euler controls.

## Periodic Burgers in fv2d

Run a [version 2 Burgers case](case-files.md#periodic-2d-schema-version-2) with the normal
`fv2d --case` options. The manifest records `model: "burgers"`, `flux: "rusanov"`, case provenance,
the planning and stop CFLs, and `exact_real_refinement`. The latter lists MD-BURGERS-2D-C/K/R/E
and includes S for SSPRK2 and SSPRK3. The run summary reports the maximum stage CFL and the number
of FE inputs above the planning CFL. A stage stop exits 2 and preserves prior successful snapshots
and diagnostics. The completion manifest is absent.

A smooth Burgers case with an `exact_solution` uses that reference. The committed pre-shock cases
use nested-grid self-comparison because the characteristic solution of their initial field requires
implicit inversion. For example:

```sh
python3 tools/periodic_convergence.py runs/burgers2d-study --case cases/burgers2d-sine-sheared-bj.json --resolutions 16,32,64,128
```

Compare successive grids at the same final time by volume-averaging their four fine cell means
onto each coarse cell. The reported rates and shock visualization are empirical.
[Exact-real contract](../../specifications/MD-burgers-2d-proposal.md)

## Euler and Burgers parity studies

The study uses periodic uniform 1D and Cartesian 2D meshes. It compares first order with forward Euler,
MUSCL with van Leer and SSPRK2, and WENO5 with SSPRK3. Run it with the native drivers from the revision you want to measure.

```sh
lake build --wfail fv1d fv2d
python3 tools/fv_parity_study.py euler-2d runs/euler-2d --revision "$(git rev-parse HEAD)"
python3 tools/render_fv_parity_study.py runs/euler-2d figures
```

The other scenarios are `euler-1d`, `burgers-1d` and `burgers-2d`. The renderer requires NumPy, Matplotlib and FFmpeg.
The workflow **Euler and Burgers numerical studies** can run the numerical studies separately from ordinary PR CI.

The smooth tests compare volume-weighted errors for each conserved component with cell averages of a translated
Euler contact or the pre-shock Burgers characteristic solution. A halved planning CFL on the finest WENO grid
measures timestep sensitivity. Periodic balance is checked against the initial integral at every recorded step.
The longer runs produce native snapshots for a Burgers shock or an Euler pressure pulse. The video shows the three
methods on the same display scale and labels the actual sampled physical time in every panel. The recorded values
and observed refinement rates describe binary64 simulations.
