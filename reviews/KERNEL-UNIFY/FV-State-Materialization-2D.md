# Indexed FV state materialization qualification

[Hosted run 48360014635](https://github.com/rois1995/CFD_Lean/actions/runs/48360014635)
compared candidate `bf728ec0fd9a35a63ceb1d8065c5fe132a797d3d` with the
frozen baseline `e0834eff1d0cee6e33f6b0fe566702376b15e5d7` on an AMD EPYC
9V45 runner, ubuntu26 `20261129.15.1`, with Lean 4.36.0.
The [qualification artifact](https://github.com/rois1995/CFD_Lean/actions/runs/48360014635/artifacts/16313685516)
has digest `sha256:7d4bee432f7f2796671824825cc3846504c8fb171f236b96f7c696700430757d`.
It records both executable digests, the instrumentation diffs, fixtures,
all timed samples and the compared words.

The shared component law proves eager evaluation preserves a state under
the existing pack/unpack round trip. `firstOrderStepStored_eq` proves
equality of cells, interior transfers and boundary transfers together.
The indexed driver uses the stored step for Euler and the original step
for scalar advection through the same loop.

The paired rows report per-run medians from six opposite-order pairs
after warm-up and with equal batch sizes. The four-step rows report a
single bounded candidate run. Every eligible native gate passed.

| Case and step count | Baseline (ms) | Stored (ms) | Ratio | Gate |
| --- | ---: | ---: | ---: | ---: |
| euler-triangles-1 | 0.3397 | 0.1868 | 0.5499× | 1.05× |
| euler-triangles-2 | 31.4263 | 0.1973 | 0.0063× | 0.80× |
| euler-patch-1 | 0.8033 | 0.3779 | 0.4705× | 1.05× |
| euler-patch-2 | 108.2526 | 0.4210 | 0.0039× | 0.80× |
| euler-grid16-2 | 432.3885 | 1.5378 | 0.0036× | 1.05× |
| scalar-triangles-1 | 0.0396 | 0.0406 | 1.0255× | 1.05× |
| scalar-patch-1 | 0.0440 | 0.0448 | 1.0189× | 1.05× |
| euler-triangles-4 | — | 0.2733 | — | 30 s bound |
| euler-patch-4 | — | 0.6305 | — | 30 s bound |
| euler-grid16-4 | — | 2.3675 | — | 30 s bound |

The paired runs agree on full driver dump output. The Euler runs also
agree with the [independent binary64 oracle](../../benchmarks/ReviewCases/euler2d_binary64_oracle.py)
on every component of every cell and transfer, including step four on all
three Euler meshes. The [16-cell case](../../cases/fixed-euler-grid16.json)
uses nonuniform initial density and pressure. It supplies the larger-case
parity and timing control. The original implementation was timed at up to
two steps on this run. The independent oracle supplies the four-step
reference.

Use the [paired workflow](../../.github/workflows/fv-state-materialization.yml)
to reproduce the builds and checks. The qualification does not cover the
separate 1D reuse tranche or new bindings for Burgers or advection.
