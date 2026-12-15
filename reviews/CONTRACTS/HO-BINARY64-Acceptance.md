# High-order Burgers binary64 acceptance

The independent cumulative review accepted HO64-REF, HO64-MUSCL, HO64-RUN
and HO64-WENO. The accepted checker covers periodic uniform 1D Burgers with
the Rusanov flux, SSPRK3 and either van Leer MUSCL or WENO-JS5. The bound is
the weighted L1 arithmetic discrepancy against the shared real discretization
at exact saved binary64 timesteps.

| Binding | Revision |
| --- | --- |
| Develop base | `4f9b0391bd5a4ec30bbd7c8da9cc2fbe4c0dbcf2` |
| Reviewed candidate | `9f08413bcd3faacb3af084928dce880b52fe0246` |
| Reviewed and merged tree | `c4f963289437c0016c90f6c49a47ed98bc54decc` |
| Merged on develop | `b251de460eeadd2ef8a117d57d071fa8fde43a9d` |
| Independent session | `5b77c4f8-20ef-4530-a380-27f173247100` |
| Original verdict SHA-256 | `5afe69bc5a394d26642b8b996df977fd5ee3e82b524c92eb30a2d13c75043beb` |
| Component PRs and cumulative review | [PR #354](https://github.com/rois1995/CFD_Lean/pull/354) |

Claude Opus 5.5 at medium effort returned **ACCEPT** with no mandatory
findings after read-only source inspection and checking hosted artifacts.
The reviewer also recomputed the detailed WENO trajectories with an
independent decimal implementation. The review distinguishes the
scientific proof revision from the measured executable digest. The archive
preserves the original verdict and the two earlier freezes.

The 8-, 16- and 32-cell native runs for both methods and both nonconstant
profiles passed. The independent WENO extrema comparison needed the frozen
320-bit retry after an inconclusive 160-bit comparison. The cumulative
comparison used the exact saved words. Their sum differed by `2^-60` from
the nominal target in the reviewed case. The native replay retained 39
controls and the original FP3 replay retained its 20 controls. [Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/49451824489), [main-package comparator](https://github.com/rois1995/CFD_Lean/actions/runs/49451852663), [FP comparator](https://github.com/rois1995/CFD_Lean/actions/runs/49451855770).

Two checker fixtures differed from the frozen examples in ways the reviewer
classified as nonblocking. The undecided-sign fixture varies additional
cells, and the saved-successor mutation uses the rational trace. Both
fixtures exercise the stated refusal. The WENO compiler equality was proved
after the scientific pin. The qualification hashes the executable that
contains the compiled path. The current qualification records used in CI are
temporary fixture records. Production authentication and distribution
remain open.
