# Independent review of the positional fv1d CLI retirement

Review the candidate SHA identified in [PR #129](https://github.com/rois1995/CFD_Lean/pull/129) against its current
`develop` base. The positional reference runs for the migration are from
`edb61fdd91c05d30e93f523a592b91d975efbbc7` (the #128 merge). Review the
[driver amendment](../../specifications/FV1D-driver-amendment-2.md) and its migration in the same PR.

1. Check the E0-X, E0b-X, E0c-X, FVA, Euler and E1/E1S invocation mappings. Exercise rejection of positional
   steps and CFL, the omitted-schedule error, and the zero-step initial-state dump and saved run.
2. Check both uniform Burgers transcripts and their regression. Confirm bitwise parity for the stated
   combinations, the bounded unlimited MUSCL difference and the historical coverage. Check the Euler minmod
   mapping, E1/E1S word regressions, case and matrix tests, and convergence step counts.
3. Check that the migration preserves the accepted dispatch, Lean proofs, trusted statements, result bindings,
   raw-type pins and historical verdicts. Verify the generated checksum evidence and CI on the candidate SHA.

Return accept, accept with mandatory fixes, or reject. Include the reviewed SHA and identify any mandatory fixes.
