# FV1D positional CLI retirement acceptance

The independent reviewer accepted [driver amendment 2](../../specifications/FV1D-driver-amendment-2.md) and its
migration in [PR #129](https://github.com/rois1995/CFD_Lean/pull/129) at the following revision.

> ACCEPT DRIVER RETIREMENT AMENDMENT for PR #129 at:
>
> a9ad77ec14e6bc6569dca7a859995fe9756817ef

The reviewer found the invocation mappings complete and the regression evidence sufficient. First order and
every limited MUSCL scheme preserved the tested binary64 values, and the unlimited MUSCL differences stayed
within the documented bounds. The migration preserved the accepted dispatch, proofs, trusted statements,
result bindings, raw-type pins and historical verdicts. The review found no blocking items.
[Integration CI on the reviewed revision](https://github.com/rois1995/CFD_Lean/actions/runs/47128549823) ·
[Documentation CI on the reviewed revision](https://github.com/rois1995/CFD_Lean/actions/runs/47128549630)

The reviewer asked that the transcript provenance remain visible. The historical stdout comes from the
standalone driver at `f537bea481ffe58337f1627ac6ab8d0a4c2d2af0`, with command headings updated in amendment 1.
The unified transcript records command headings, stdout and diagnostics reconstructed from saved binary64 run data.
[Historical transcript](../../benchmarks/fv1d/burgers-uniform.txt) ·
[Unified transcript](../../benchmarks/fv1d/burgers-uniform-unified.txt)
