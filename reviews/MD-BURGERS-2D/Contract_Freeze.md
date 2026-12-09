# Independent freeze of periodic 2D Burgers

The independent reviewer accepted MD-BURGERS-2D-C/K/R/Z/E/S and the native case-driver requirements
in [PR #130](https://github.com/rois1995/CFD_Lean/pull/130) with no blocking items.
The following implementation conditions are part of the freeze.

| Pin | Value |
| --- | --- |
| Reviewed revision | `84307852031243252f4e1829253e5b3a6c758364` |
| Reviewed `develop` base | `49145dc33c8c0eb490ab1dc7830247561d16566e` |
| Proposal SHA-256 | `361ae1a55c2fac6306c1abefe8b88a6f821e2ade13b6ad45fed7cb77e075de37` |
| Reviewed result map SHA-256 | `1f3b836d29e9a19e47a0b46c73e0a816f676ada2c047cd4bbc77a1c6e0117210` |
| Rational oracle SHA-256 | `ccd6a93cbee665e38ac8604a8586d747570294b5bc08b04fc331ee55046008a0` |

| Inherited source at the reviewed revision | SHA-256 |
| --- | --- |
| [Periodic MUSCL kernel](../../CFDLean/Exec/PeriodicMUSCL.lean) | `50d0f661c576b21453eaa1d17c99047b62ead9768adeae323384b8a8e6ef3f04` |
| [Periodic MUSCL refinement](../../CFDLean/Exec/PeriodicMUSCLRefinement.lean) | `afd636f484edcd25c44c888b4cb22b65527fde7afa16ed3b238e39154f6da9a9` |
| [Fixed-mesh scatter](../../CFDLean/Exec/FixedMesh.lean) | `06d0639c01c90707891c9a987c22e324d0bce92f46bb12a1bd77f584e75fb3dd` |
| [Periodic driver](../../FV2Main.lean) | `1f4e309893a651aa38ad4d7b619ce3c6a1dd6f9dbc136ebcf67c6ef44d974624` |
| [Periodic case reader](../../CaseFile/Planar.lean) | `a69f5d91bef0b4ecc3a2dfd8fe76350b78817dc9f82b7407836762e1f362caed` |
| [Shared stage and timestep driver](../../FV1DUnifiedDriver.lean) | `afb2a10e2272ffdc05f4a9d0f88662b45659e25ca9f7a6f50272b67c5c15fee7` |

These source hashes identify the inherited code the reviewer assessed.

## Implementation conditions

1. Add exact rational controls for the local rate, maximum speed and effective CFL.
   Cover a constant field on shears `0`, `1/2` and `3/2` with expected speed
   `|K| (|1 − s| + 1)`, the `N = 2` case in which incident records can have the same opposite
   cell, and a nonconstant Barth–Jespersen field whose reconstructed pairs determine the
   dissipation coefficients. Replay the same values through the production driver's speed
   calculation and exercise its later-stage CFL stop.
2. Assert in the native regression or `caseCheck` that the study expression's constant `s`
   equals `mesh.shear` in each committed Burgers benchmark case. This gives the intended
   periodic phase on the sheared lattice.
3. Reject `--e1-*`, `--e1i-*` and `--e1e-*` certification flags on the Burgers 2D case
   route. Include a usage-error regression.
4. Preserve the existing periodic advection output and pinned triangles and patch runs
   byte for byte.

## Review evidence and follow-up

The reviewer independently checked the flux identities, the east and north seam transfers, the
constant-state speed, the characteristic crossing times and the analytic initial cell means.
The proposal oracle passed and the reviewed checksum manifest verified. Hosted Documentation
and Integration CI also passed on the reviewed candidate.
[Documentation CI](https://github.com/rois1995/CFD_Lean/actions/runs/47375224905) ·
[Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/47375224884)

The first-order Forward Euler probe used 150 random rational fields per row and the proposal's
state-dependent speed. It recorded these updated-mean maximum-principle violation counts.

| Mesh | CFL 1 | CFL 1.1 |
| --- | --- | --- |
| `N = 2, s = 1/2` | 0 | 29 |
| `N = 3, s = 3/2` | 0 | 1 |
| `N = 4, s = 0` | 0 | 1 |
| `N = 4, s = 5/2` | 0 | 3 |

The probe is empirical. First-order maximum principles, monotonicity and L¹ contraction remain
outside the freeze. MD-BURGERS-2D-M is a [roadmap follow-up](../../roadmap/NEXT.md) for future
2D binary64 certificates and must state a provable CFL condition.

Implementation may start after the freeze merges under the
[standing authorization](../Standing_Authorization.md). Independent implementation acceptance
is a separate checkpoint.

[Reviewed proposal](../../specifications/MD-burgers-2d-proposal.md) ·
[Result map](../../specifications/MD-burgers-2d-results.json) ·
[Rational oracle](../../benchmarks/ReviewCases/md_burgers_2d_oracle.py)
