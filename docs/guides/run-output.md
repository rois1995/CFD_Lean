# Saved finite-volume runs

```sh
CFDLEAN_REVISION="$(git rev-parse HEAD)" lake exe fv1d --model euler 80 --weno \
  --output runs/wave --snapshot-every 10
lake exe fv2d --model euler --mesh triangles --output runs/triangles
```

Choose a new run directory. The drivers create its parents as needed and reject an existing directory. The existing
console report and optional `--dump` are available with or without saved output. Snapshots use solver steps, with
the actual physical time in each row. The default cadence is one step. Step zero and the completed final step are
always written. Diagnostics are written at every step.

## Format version 1

- `run.json` marks a completed run. It records the executable, model, flux, reconstruction, limiter, time integrator,
  timestep policy, parameters, mesh, component names, snapshot cadence and time range. The arguments include inline
  inputs such as custom widths. This version of the drivers consumes no external input files. Set
  `CFDLEAN_REVISION` to the revision used to build the executable when known. Otherwise `revision` is null.
- `mesh.csv` lists zero-based stable cell IDs in solver order, centroid coordinates `x,y`, and cell `measure`.
  The 1D interval is centered at `x` and has length `measure`. The optional `vertices` column contains ordered
  `x y` pairs joined with `|` for the native 2D fixtures.
- `snapshots/solution_000000.csv` and subsequent step-numbered files contain `step,time,cell_id,x,y,measure`
  followed by the component columns listed in the manifest. Euler stores density, momentum density and total
  energy density. The 1D Euler density-wave runs also include `reference.csv` with the same schema and the
  driver's analytic cell-average reference at the final recorded time.
- `diagnostics.csv` records timestep and CFL information alongside the volume-weighted integrals, drift from the
  initial integrals and component extrema. `cfl_used` measures the Burgers step against the initial maximum speed
  used to choose its fixed timestep. Euler reports the step against the cell or reconstructed face speed used for
  that step. An empty value indicates an unavailable diagnostic.
  The 2D final row also gives the realized outward boundary rate for each component.

CSV numeric values use decimal output suitable for round-tripping finite binary64 values, with signed zeros
serialized as zero. File ordering is deterministic for a given run and provenance. An interrupted run may leave
partial files in its directory. Use the manifest as the completion marker.

The files describe native `Float` runs. Exact-real refinement theorems and their assumptions live in the
mathematical and refinement layers. Native output and its diagnostics are binary64 observations.

## Plot snapshots, compare runs and export polygons

```sh
python3 tools/plot_run.py runs/wave --time 0 --time 0.125 --variable density
python3 tools/plot_run.py runs/wave --frames runs/wave-frames --variable pressure
python3 tools/plot_run.py runs/wave --diagnostic drift_density
lake exe fv1d --model euler 160 --weno --output runs/wave-fine --snapshot-every 10
python3 tools/plot_run.py runs/wave --compare runs/wave-fine --variable velocity --save comparison.svg
python3 tools/export_vtk.py runs/triangles --save triangles.vtk
```

The tools use only Python's standard library. Open the SVG files in a browser. Spatial plots show piecewise
constant cell means. `--time` selects the nearest saved snapshot and the legend shows its actual time. With no
time argument the plot uses the final snapshot. The frame sequence contains one SVG per saved step.
Each frame labels physical time and uses its own axis range. Use the diagnostic column names from
`diagnostics.csv` to plot the full time history.

Euler plots derive velocity, transverse velocity, speed or pressure from the saved conservative variables and
manifest γ. Open the legacy ASCII VTK file in a VTK-compatible viewer. The exporter uses saved polygons and
writes the conservative components as cell data.
