# Independent freeze of periodic scalar MUSCL

The independent reviewer approved MD-MUSCL-F/B/Z/K/C/R/A as written in
[PR #113](https://github.com/rois1995/CFD_Lean/pull/113). The review identified no blocking items.

| Pin | Value |
| --- | --- |
| Reviewed revision | `309058d8a910e8b0bfa6d3f689256039fed40490` |
| Reviewed base | `f929dfb0e102c0e6cf801017f1c7918e8a45ade9` |
| Proposal SHA-256 | `75f2bce5b7d85950662f1e6a14e8540605dd0ce098fa6aeed8589cd8eb116f4c` |
| MUSCL oracle SHA-256 | `f301e0a83beae6d8f0d2aa02325fe2bfc69581b53312de4c3caa47afc9b3cbc1` |
| Imported LR seam oracle SHA-256 | `afa2a1358aab64597c3878466fd32de5997c185a64f99f73357748f172e8fe28` |
| Imported periodic mesh oracle SHA-256 | `28029498a27da5ff981157b60a4c9594b4da1aa5189efb1d18e0ec24525ab93f` |

Define the cellwise limiter through a generic `factorAt` helper taking the field, gradient
and four ordered neighbor-label and offset pairs. The periodic incidence table specializes
this helper. State the factor range and local bounds through that helper, and transport it
through the cell equivalence for MD-MUSCL-R.

The nonwrapping cardinal-stencil hypothesis of MD-MUSCL-A implies `N ≥ 3` for a cell.
The two-cell-per-direction fixture exercises nonlinear limiting and the periodic seams.
The affine oracle uses `N = 4` so both endpoints of the tested faces admit nonwrapping stencils.

The freeze covers exact-real reconstruction and one Forward Euler update. The bound applies
to traces. Updated-mean bounds, CFL and order claims, executable refinement and SSP
composition remain outside this freeze. Implementation acceptance is a separate review.

[Reviewed proposal](../../specifications/MD-muscl-proposal.md) ·
[Rational oracle](../../benchmarks/ReviewCases/md_muscl_oracle.py)
