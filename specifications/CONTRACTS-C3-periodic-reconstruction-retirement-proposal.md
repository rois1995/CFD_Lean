# C3 · Retire duplicate periodic reconstruction and transfers

Use the active shared periodic reconstruction and transfers in verification and
remove the superseded array implementations. The archive is the exact integrated
[#310 revision](https://github.com/rois1995/CFD_Lean/pull/310)
`a20f06dc47d1d1bd0be7712f0c67102abd590864`, tree
`07c293c96f2030319d5947e240716332fcd1bd55`.
The [result map](CONTRACTS-C3-periodic-reconstruction-retirement-results.json)
pins the affected historical statements, surviving exact types and source
files. This advances the
[C3 retirement criteria](CONTRACTS-proposal.md#6-legacy-retirement-c3)
and closes the compatibility obligations left by the
[periodic transfer migration](CONTRACTS-C3-periodic-transfer-proposal.md).
The [rate acceptance](../reviews/CONTRACTS/C3-Periodic-Rate-Acceptance.md)
provides the preceding native replay and type evidence.

## Principles compliance

Apply [principles](../roadmap/PRINCIPLES.md) 1, 2, 4, 5, 7 through 12,
14 and 18 and [sequencing](../roadmap/SEQUENCING.md) §§4, 8, 10, 13–14.
Reuse `Reconstruction2D.rawGradient`, `barthJespersen`, `reconstruct`
and `supplied` on indexed seam data, `lift` for face traces,
`Fixed2D.faceArrays` for transfer evaluation, and the shared indexed
residual, rate and tableau bindings for the update. Keep model-specific
capabilities in the existing model instances. The numerical driver
already uses this path. This tranche introduces no new model, mesh,
arithmetic profile or copied kernel layer. Mathematical face-index
references and rational oracles keep their independent role.

## Claims and hypotheses

| Result | Scope |
| --- | --- |
| C3-PER-RECON-ARCHIVE | Archive the periodic advection gradient and factor arrays, trace and transfer entry points, the private empty-boundary adapter and the periodic Burgers trace and transfer entry points and redundant flux alias. Replay the historical comparison types and allowed axioms on the pinned tree. |
| C3-PER-RECON-REAL | Relate the shared selected gradients, BJ factors, face pairs, transfers and cell result to the same independent exact-real reference on the same sheared periodic mesh for `2 ≤ N`. Keep the prior modes, face orientations and cell/face relabel maps. Preserve the FE and SSP statements whose endpoints already use the shared step and the independent reference, with their original types. |
| C3-PER-RECON-ZERO | Under the same exact-real setting, zero supplied factors give the first-order traces, transfers, residual, FE and SSP outputs. State the intermediate equalities using shared paths and preserve the exact types of the already migrated FE and SSP statements. |
| C3-PER-RECON-NATIVE | The selected gradient solve, four-incidence extrema tree, owner/neighbor offsets, upwind and Rusanov order, scatter, rates, stage recomputation and all saved native words keep their accepted behavior. Run the exact native replays and independently expected rational controls. Preserve the active shared CFL theorem and the compiled preceding archive. |

Advection uses the upwind transfer of the selected constant velocity.
Burgers uses the diagonal Burgers Rusanov transfer with the same
integrated speed. The underlying scalar hypotheses and signed exact-real
claims are unchanged. The production rate coefficient
`PeriodicBurgers.dissipation` is already a shared model-speed binding and
is part of the accepted CFL theorem type. It stays in use. The common
incident geometry, low-level arithmetic helpers, and model, driver and
checker dispatch functions remain active.

## Executable crosswalk and pins

- The retired definitions and the historical theorem types belong to the
  archived tree. Validate at the archive every affected statement listed
  in the map, including the compatibility lemmas whose old endpoint is
  removed. Check the original raw type and axiom set before evaluating
  any transport.
- For gradient and limiter refinements, replace the read of
  `rawGradients seam u` by `rawGradient seam u.get` at that same cell,
  and the following `factors` read by `barthJespersen` applied to that
  same input, cell and gradient. The reference gradient and factor, real
  seam, original cell and all hypotheses are retained.
- For each trace refinement use the shared lifted `facePair` at the
  same oriented interior face. The ordinary reconstruction uses
  `reconstruct`. The supplied-factor case uses `supplied`. Prove the
  exact-real trace from `lift_scalar` and the real reconstruction
  premises. Evaluate transfers using the shared `Fixed2D.faceArrays`
  or its pointwise common transfer. The flux refinement uses
  `Instances.burgersDiagonalTransfer` on the same area and traces.
- Transport each residual interpretation to the shared residual acting on
  these transfers with zero boundary cardinality, interpreted at the
  same physical cell. Reuse the fixed-mesh scatter refinement where it
  provides the comparison with the independent real sum. Keep the
  independent exact-real reference and geometry. Derive and check the FE
  and SSP comparisons with their original statements. Keep the same
  supplied-factor reindex and conservation controls. In the zero-factor
  case use `Reconstruction2D.supplied_zero` on the same grid, topology
  and seam, then congruence through lift, transfer, residual and update.
- Archive the old KU2-E self-comparisons with superseded executable
  endpoints. The live MD numerical statements are transported using the
  substitutions above, preserving independent right-hand sides,
  quantify-over-inputs scope and existing premises. Maintain live result
  bindings for these replacements and the pinned catalog entries for
  the originals. Check the typed transport in the archive by unfolding
  the endpoint adapters or using their per-face equality witnesses.
  A proposition transport for a changed endpoint must compare the old
  and new conclusions under the same parameters and hypotheses.
- For each ledger source, hash the full active successor and the full
  archived blob before projecting an older source pin, then apply the
  existing rate and residual projections in chronological order from the
  latest migration to the earliest. Keep #309, #310, the signed U2 and
  MD ledgers and their archived controls reproducible. Restrict changes
  to projection and source pins affected by this tranche. An unset
  successor digest cannot authorize a substituted input.
- Rational fixtures must evaluate the shared helpers and the existing
  kernel. Retain the expected rational literals and oracle outputs,
  including zero factors, fresh versus stale factors, constants, balance
  and the relabelled case. Keep the historical fixture sources available
  by Git revision.

## Acceptance checks

1. Compile the exact baseline archive and its transport against the
   pinned Lean toolchain. Check all recorded old types and axiom sets.
   Compile the live bindings, exact type checks for unchanged statements,
   and the updated active theorem catalog.
2. Run the active environment and dependency walk over the drivers,
   indexed assembly and signed proof consumers, including private names,
   generated descendants and compiler replacements. The retired
   definitions and their compatibility-only theorem endpoints must be
   absent. A fresh implementation of the historical arrays in a proof
   adapter would fail the no-copy review.
3. Re-run the exact 36 periodic stage and 19 U2 native comparisons at
   their existing baselines, including the Burgers stage refusal at
   step 1, stage 2, cell 8 and its three partial files. Run the rational
   controls and existing indexed timing gate of 1.5. Record the actual
   compiled archive and integration trees and the evidence artifacts.
4. Freeze the source and result map digests before removing declarations.
   Review the exact integrated candidate, including the old-to-live type
   transports, pin projection, closure, native and rational evidence,
   as one reconstruction-and-transfer batch.
