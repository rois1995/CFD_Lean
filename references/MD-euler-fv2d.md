# First-order Euler on the fixed-mesh executable

Stack parent `adb6f9220c6fece7f0ebd2154a8a9aaad29b08ab` supplies the checked mesh and signed face loop.
The [proposal-only revision](../specifications/MD-euler-fv2d-proposal.md) is
`d05ef5e3f142875914f7133055bcfe7f3320d318`. The owner authorized provisional implementation.
The [independent acceptance](../reviews/E2/Acceptance.md) records the contract freeze and implementation verdict.

| Claim | Proof and reuse |
|---|---|
| E2-F | `FixedEuler.physical` uses the existing ideal-gas `physicalFlux` on the full oriented area vector. `flux_consistent` and `flux_reverse` characterize the local Rusanov flux. The speed is scaled by area exactly once. |
| E2-K | `constant_step` uses the linearity of the existing physical flux, MD-K and the zero-residual update. Realized exterior flux compatibility and per-cell vector closure are separate hypotheses. |
| E2-C | `component_balance` projects MD-U onto density, either momentum coordinate or energy. With an empty boundary its rightmost sum is zero. |
| E2-U | `Euler.flux_refines` identifies the executable specialization of `FV1D.face` with the mathematical area flux. `Euler.euler_step_refines` then applies FGA's model-independent step correspondence. |

[Mathematics](../CFDLean/Schemes/FixedMeshEuler.lean) · [Physics adapter](../CFDLean/Exec/Euler2D.lean) ·
[Array refinement](../CFDLean/Exec/Euler2DRefinement.lean) · [Result map](../specifications/MD-euler-fv2d-results.json)

## Reproduce the references

```sh
lake build --wfail fv2d ReviewCases.FixedEulerControl
lake exe fv2d --model scalar --mesh triangles --dump
lake exe fv2d --model scalar --mesh patch --dump
lake exe fv2d --model euler --mesh triangles --dump
lake exe fv2d --model euler --mesh patch --dump
python3 scripts/test_fv2d.py -v
```

Each command advances one step with dt = 1/8. Omitting the mesh selects the unequal triangles. The driver prints the
volume-weighted amounts before and after the step and the realized outward boundary rate. `--dump` adds interior
transfers in record order and updated means in cell order. Euler components are density, x momentum density,
y momentum density and energy density. Both Euler fixtures copy the old owner state to the exterior and use γ=2.

The [Lean control](../benchmarks/ReviewCases/FixedEulerControl.lean) checks both input states' admissibility, the oblique
transfer and its reversal, the four boundary transfers and both updated states. The [native controls](../scripts/test_fv2d.py)
check every dumped component, all four balances, scalar parity on both meshes and a uniform Euler patch. The unequal
triangle undergoes prescribed exchange. Its total energy rises from 35 to 79/2 because the outward energy rate is −36.

The exact-real proofs apply to the real interpretation of the kernel. The driver uses binary64. Arithmetic-error
certification, positivity after stepping, multidimensional reconstruction and external mesh input remain outside this scope.
