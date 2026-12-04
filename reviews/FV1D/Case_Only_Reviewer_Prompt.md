# Independent review of the case-file-only fv1d interface

Review the candidate SHA identified in [PR #135](https://github.com/rois1995/CFD_Lean/pull/135) against its current
`develop` base. The amendment-2 reference runs use `22bf0fcf6d8d3c1a9e32c4def1022f898cccc68f`. Review the
[driver amendment](../../specifications/FV1D-driver-amendment-3.md) and migration together.

1. Check the E0-X, E0b-X, E0c-X, FVA, Euler, E1, E1S and zero-step invocation mappings. Exercise all retired option
   diagnostics, no-case usage, the allowed overrides and fixed-only zero-step validation.
2. Check both historical Burgers transcripts and the case transcript comparison. Review the measured input,
   timestep, final-state and Euler sampling bounds. Check the E1/E1S word regressions, original-case output digests,
   96-combination coverage, timestep controls and stage replay. Check the Burgers characteristic reference guards
   and order comparisons alongside the Euler exact and self-convergence paths.
3. Check preservation of the accepted dispatch, Lean proofs, trusted statements, result bindings, raw-type pins,
   checkers and historical verdicts. Verify the generated checksum evidence and CI on the candidate SHA.

Return accept, accept with mandatory fixes, or reject. Include the reviewed SHA and identify any mandatory fixes.
