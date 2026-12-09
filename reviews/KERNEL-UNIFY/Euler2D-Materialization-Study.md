# Euler 2D cell materialization study

The [study job](https://github.com/rois1995/CFD_Lean/actions/runs/48334056598/job/148410068278)
ran at `99abb9d81b377f64b647b826280e0bbaf4fb4738`, based on
`4c06d9d5a67d627bafed3ae9a50b826cf1815089`. It compiled an instrumented
`fv2d` with Lean 4.36.0 on an AMD EPYC 9V74 runner (ubuntu26
`20261129.15.1`). The [artifact](https://github.com/rois1995/CFD_Lean/actions/runs/48334056598/artifacts/16301676454)
has GitHub digest `sha256:cff6d9baf54d19751ba5c503763590b483d636131463e5f66e7b7212dada5847`.
It includes the complete raw records, all six case inputs, executable
provenance, and the temporary patch (`instrumentation.diff`, SHA-256
`eabe061dc1fd2b7b7cc4cf66352e40ce787fb599410aaa8cb528a4c2520e0448`).

Both modes use the same executable and indexed first-order FE loop. The
stored mode evaluates all four components of each updated cell into a
vector before that cell enters the next step. Timed runs disable word
printing and alternate baseline, stored, stored, baseline. The table uses
the median of both samples. Separate correctness runs compare full
binary64 records for cells, interior transfers and boundary transfers at
every common step. They also compare full dump output when the baseline
finishes.

| Mesh | Requested steps | Compared steps | Baseline (ms) | Stored (ms) | Stored / baseline |
| --- | ---: | ---: | ---: | ---: | ---: |
| Triangles | 1 | 1 | 0.4851 | 0.4767 | 0.9827× |
| Triangles | 2 | 2 | 47.7994 | 0.6049 | 0.0127× |
| Triangles | 4 | 3 | Timed out | 0.9645 | — |
| Patch | 1 | 1 | 1.1711 | 1.1797 | 1.0074× |
| Patch | 2 | 2 | 165.9342 | 1.5916 | 0.0096× |
| Patch | 4 | 3 | Timed out | 2.5517 | — |

All compared words match. The baseline timed out at 30 seconds in both
four-step cases, after emitting the first three word records. Both stored
runs finished. The fourth stored record is available in the artifact,
without a corresponding baseline record for bitwise comparison.

The one-step costs are similar. The two-step runs take about 1.3% and
1.0% of baseline time. In the baseline, a cell component can be a
function that captures the calculations of previous steps. Repeated reads
through neighbouring face states can therefore repeat those calculations.
The stored path evaluates the component once at the step boundary. This
study measures two small fixed meshes. A production change needs a separate
decision and qualification under the accepted indexed Euler scope.

## Reproduce

Use the [workflow commands at the measured revision](https://github.com/rois1995/CFD_Lean/blob/99abb9d81b377f64b647b826280e0bbaf4fb4738/.github/workflows/euler2d-materialization-study.yml)
in a clean disposable checkout. The [study script](../../scripts/study_euler2d_materialization.py)
instruments that checkout before compiling. The timed and checked runs
use the accepted [triangles](../../cases/fixed-euler-triangles.json) and
[patch](../../cases/fixed-euler-patch.json) cases with only the step count
changed. The earlier run at `e103f3a` used multiline word output.
The measured revision uses one validated JSON record per step so the
comparison covers every cell and transfer.
