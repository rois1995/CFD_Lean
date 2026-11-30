# Independent freeze of LR amendment 1 for periodic seams

The independent reviewer approved LR-A1-K, LR-A1-A, LR-A1-O, LR-A1-R, LR-A1-Z and
MD-MESH-LR as written in [PR #104](https://github.com/rois1995/CFD_Lean/pull/104).
The reviewer requested no blocking changes to the scientific scope.

| Pin | Value |
| --- | --- |
| Reviewed revision | `1a4f35d6814065b43f9abb711dcab5afc6d08098` |
| Reviewed base | `6d5c5e33c864c6da61fc890992033cddfd919ddc` |
| Amendment SHA-256 | `6c8fb0c61a632443a4e5dd234feeef08ce9a09a7d6e4490d6effd696705556a4` |
| Periodic mesh oracle SHA-256 | `28029498a27da5ff981157b60a4c9594b4da1aa5189efb1d18e0ec24525ab93f` |
| Amendment oracle SHA-256 | `afa2a1358aab64597c3878466fd32de5997c185a64f99f73357748f172e8fe28` |

The contract covers the explicit displacement solve, incident-cell offsets, the original chart
specializations, periodic seam geometry, and the exact-real indexed stencil readings. The
affine claim uses nonwrapping stencils and chart-local faces. Reversal swaps the offset slots
with their cells, while relabeling preserves the order of the slots.

Preserve the original LR and MD-MESH-X declarations and pins. Use a separate seam generator.
Bind MD-MESH-LR only in the MD-MESH result map after implementation. The reviewer suggested
keeping the accepted LR definition bodies intact and stating the specialization equalities
separately. Independent implementation acceptance follows on its own candidate.

[Reviewed amendment](../../specifications/MD-linear-reconstruction-amendment-1.md) ·
[Periodic mesh oracle](../../benchmarks/ReviewCases/periodic_mesh_oracle.py) ·
[Amendment oracle](../../benchmarks/ReviewCases/lr_periodic_seam_oracle.py)
