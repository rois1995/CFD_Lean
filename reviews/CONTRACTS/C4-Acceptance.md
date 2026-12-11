# C4 independent implementation acceptance

Claude Opus 5.5 at medium effort approved the C4 claim bindings at
`d95e2438439a36e429963082e0a8f6c5ce958188`. The mathematical implementation
landed on `develop` at `9913d505fc1f5d578d220aac8fff55860aa57fc0`. The
[result map](../../specifications/CONTRACTS-C4-results.json) binds ten
declarations and their exact raw types. Integration verifies the bindings and
the project axiom policy.

| PR | Integrated revision | Matching tree | Integration CI |
| --- | --- | --- | --- |
| [#259](https://github.com/rois1995/CFD_Lean/pull/259) | `2a89581596b29e627005c03e965591c516ceec3e` | `f8ca734d44b35662981e469bce52309b8287f088` | [48625528436](https://github.com/rois1995/CFD_Lean/actions/runs/48625528436) |
| [#260](https://github.com/rois1995/CFD_Lean/pull/260) | `9913d505fc1f5d578d220aac8fff55860aa57fc0` | `ba816246818415c2c70477750ec476602b0690f4` | [48625532197](https://github.com/rois1995/CFD_Lean/actions/runs/48625532197) |
| [#269](https://github.com/rois1995/CFD_Lean/pull/269) | `7cd352fe8d604206fb67d26c5ba1432ad2b686db` | `69da0ddfae34d2cb6d4f2a47980405153adfc519` | [48633155869](https://github.com/rois1995/CFD_Lean/actions/runs/48633155869) |

- **C4-RESIDUAL accepted.** The shared Forward Euler operator assembles the convective and diffusive face transfers and the integrated source once. The rational step casts to the exact-real step. Setting diffusion and source to zero gives the existing advection step.
- **C4-BALANCE accepted.** Both periodic face contributions telescope. The weighted amount changes by the integrated prescribed source multiplied by the timestep.
- **C4-CFL accepted.** The joint CFL gives nonnegative weights summing to one and the source-shifted invariant interval. The paired rational control where both separate restrictions hold and the joint restriction fails produces a negative component.

The [hosted replay](https://github.com/rois1995/CFD_Lean/actions/runs/48625532197/artifacts/16448306378)
records all nine compiled Lean fixture outputs and matches the independent
fraction oracle. The accepted scope is exact-real, scalar, uniform periodic
and Forward Euler.
