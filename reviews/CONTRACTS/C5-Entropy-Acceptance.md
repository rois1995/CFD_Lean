# Independent acceptance of fully discrete Burgers entropy C5

The cumulative independent verdict is **ACCEPT** for the [C5 implementation](https://github.com/rois1995/CFD_Lean/pull/359). Claude Opus 5.5 ran at medium effort in a fresh read-only session `1c763ba2-be9e-46cf-ad14-ced4bb962e19`. The original verdict SHA-256 is `d3c0a5f124ca2f1ec3dbceb59fad4909b366624286423a200b96b31b6447b71a`.

| Binding | SHA |
| --- | --- |
| Develop base | `b251de460eeadd2ef8a117d57d071fa8fde43a9d` |
| Candidate head | `27853e05f88e10d7923347bf1bc2a7f7ad9e5ec9` |
| Accepted tree | `bea0352ea90bfec5275669fbe0c6460e7075b49b` |
| Verified develop merge | `cdb77305a63c9221f4708a3e59f3194253ca7d6a` |

The verdict covers [the frozen contract](../../specifications/CONTRACTS-C5-ENTROPY-proposal.md), all three claims in the [result map](../../specifications/CONTRACTS-C5-ENTROPY-results.json) and all ten theorem bindings.

- **C5-FE** proves the local quadratic entropy inequality, global dissipation and mass conservation for first-order uniform periodic Burgers with Rusanov under the per-cell bound `dt / dx * (α_left + α_right) ≤ 1 / 3`.
- **C5-SSP** proves the local effective entropy flux balance and the global bound and mass conservation for SSPRK2 and SSPRK3. The bound is applied to the actual inputs of every Forward Euler operation in the shared tableau.
- **C5-HO** proves global quadratic entropy dissipation and mass conservation for successful exact-real and exact-rational checked MUSCL and WENO stages and complete schedules. The criterion checks the same conservative transfers applied by the shared kernel. A stage may take the first-order route after its CFL check or refuse. The experimental binary64 output records the signed defect of a fixed native run.

The reviewer independently recalculated the first-order and SSP fixtures, the synthetic threshold cases, the retained MUSCL stages and the positive FE cases. The face fluxes and energy changes matched for all 96 independently recalculated rows on 8 and 16 cells. The reviewer decoded the actual saved words for the native diagnostics and obtained the same signed defects.

[The C5/B4 external comparator](https://github.com/rois1995/CFD_Lean/actions/runs/49485054201) and [the cumulative integration](https://github.com/rois1995/CFD_Lean/actions/runs/49485061916) passed. CI verified 100 fixtures, compared the committed evidence with the regenerated inventory and preserved the 1,116 historical pins. The [native C5 replay](https://github.com/rois1995/CFD_Lean/actions/runs/49485061909/artifacts/16854062048), ZIP SHA-256 `c27641af58494770f183531735ed64795e9b595fbb223b4e22fd94c8f78dbee1`, checked all 192 rational cases. The [HLLX compatibility replay](https://github.com/rois1995/CFD_Lean/actions/runs/49485062063/artifacts/16856790093), ZIP SHA-256 `47b13ccd38b71b82c5fead5bc3b07bba2df1a0c13ba567c16f062afc93177418`, repeated the 39 historical cases and ten control families.

The reviewer recorded the arithmetic scope stated above and five informational observations. The first-order checked scheduler has no independent successful-call theorem in this contract. The first counterexample for each scheme is sent through the production callback, and the complete search uses the same shared face computation and selector. Invalid parameters are refused at entry and reported at slot zero by the stage API. The production-margin guard fixes the order of refusal reasons. The reviewed diff archives the accepted HO64 results from the preceding workstream. No mandatory finding is open.

Both [post-merge develop build](https://github.com/rois1995/CFD_Lean/actions/runs/49493578101) and [documentation CI](https://github.com/rois1995/CFD_Lean/actions/runs/49493578113) passed on the verified merge.
