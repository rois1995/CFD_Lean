# MD-MUSCL-X periodic case-file driver acceptance

The independent reviewer accepted [driver amendment 1](../../specifications/MD-muscl-exec-driver-amendment-1.md)
and its migration in [PR #137](https://github.com/rois1995/CFD_Lean/pull/137) at the following revision.

> ACCEPT MD-MUSCL-X DRIVER AMENDMENT 1 for PR #137 at:
>
> 80ad81ad
>
> The periodic driver obligations and the 24-run study are carried to committed case files. Timesteps and geometry are
> bitwise pinned and states and orders stay within stated, measured bounds. Fixtures, accepted kernels, bindings, raw
> types, historical records and all fv1d behaviour are preserved.

The full reviewed SHA is `80ad81ad38fa9ffecc635690d7d417c6dcddce07`, based on
`develop` at `2f3a28d8d47d293aaad36a34a517165738b84d59`. The review found no blocking items.
[Integration CI on the reviewed revision](https://github.com/rois1995/CFD_Lean/actions/runs/47327611474) ·
[Documentation CI on the reviewed revision](https://github.com/rois1995/CFD_Lean/actions/runs/47327611120)

The follow-up added a bitwise stage replay for all three integrators and reconstruction modes on both mesh
families. The hosted study reran all 24 cases after integrating E1I-M, at
`73b267b6e6fa05d133d9e9c8c86b4f4eaa5682bf` on the `1cc3a42` base.
[Hosted study](https://github.com/rois1995/CFD_Lean/actions/runs/47348776164) ·
[Case study record](Driver_Case_Study.md) ·
[Former driver pins](../../benchmarks/fv2d/periodic-case-baseline.json)

The shared timestep diagnostic retains the spelling checked by the existing
[1D stage replay](../../benchmarks/FV1DDriverStageReplay.lean).
