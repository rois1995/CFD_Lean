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

### Frozen shared theorem signatures

These signatures use the same namespaces as the old names.
`FV` is `CFDLean.Exec.FV`. Open the existing `Mesh2D` and
`PeriodicMesh2D` names as needed. In the generated-mesh signatures,
`grid h s`, `seam h s` and `topology s` below stand for
`PeriodicMUSCL.realMesh h s`, `PeriodicMUSCL.realSeam h s` and
`FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s`.
The following are exact local abbreviations for the common expressions
in the signatures. They do not add executable definitions or new
library API.

```lean
-- g and t are the records and their indexed topology, z is their seam,
-- r is the selected reconstruction, M is the selected model, F its transfer.
pair g t z M r u f :=
  FV.facePair (m := FV.Indexed2D.mesh g t)
    (fun (_ : Unit) _ tag _ => Fin.elim0 tag) ()
    (FV.Periodic2D.stageTraces g t z M r u) (.inl f)
inside g t z M r F u :=
  (FV.Fixed2D.faceArrays g t F
    (FV.Periodic2D.stageTraces g t z M r u) (Vector.ofFn Fin.elim0)).1
residual g t M fs k :=
  FV.scatter (m := FV.Indexed2D.mesh g t) M (FV.Indexed2D.cellIndex g t)
    (FV.Indexed2D.faceValues fs.get (Fin.elim0 : Fin 0 → ℝ)) k
selected g t z mode := FV.Reconstruction2D.reconstruct g t z mode 1
withZero g t z := FV.Reconstruction2D.supplied g t z (fun _ => 0)
```

The phase before the transfer uses the same stage trace and orientation
as the driver. Empty exterior data is spelled out at the call to
`Fixed2D.faceArrays`. The two sides of each `pair` are ordered owner
then neighbor. No public type names `Periodic2D.noBoundary`.

#### Advection and model-independent reconstruction

In these statements the velocity is arbitrary. The legacy traces
comparison did not mention velocity. The archive transport shows the
new trace equality for every velocity using the absence of a variable
map and the always-valid trace test of the fixed advection model.

```lean
theorem rawGradients_refine (h : 2 ≤ N) (s : ℝ) (u : Values ℝ (N * N)) (k : Cell N) :
    areaVector (FV.Reconstruction2D.rawGradient (seam h s) u.get (cellIndex N k)) =
      PeriodicScalarMUSCL.rawGradient h s (read u) k

theorem factors_refine (h : 2 ≤ N) (s : ℝ) (u : Values ℝ (N * N)) (k : Cell N) :
    let i := cellIndex N k
    FV.Reconstruction2D.barthJespersen 1 (seam h s) u.get i
      (FV.Reconstruction2D.rawGradient (seam h s) u.get i) =
      PeriodicScalarMUSCL.factor h s (read u) k

theorem traces_refine (mode : Mode) (h : 2 ≤ N) (s : ℝ) (v : Area ℝ)
    (u : Values ℝ (N * N)) (f : Face N) :
    let g := grid h s
    let t := topology s
    let z := seam h s
    pair g t z (FV.Periodic2D.advectionModel v) (selected g t z mode) u (faceIndex N f) =
      refTraces mode h s (read u) f

theorem transfers_refine (mode : Mode) (h : 2 ≤ N) (s : ℝ) (v : Area ℝ)
    (u : Values ℝ (N * N)) (f : Face N) :
    let g := grid h s
    let t := topology s
    let z := seam h s
    let fs := inside g t z (FV.Periodic2D.advectionModel v) (selected g t z mode)
      (FV.upwind (dotPair v)) u
    fs[faceIndex N f] = refFlux mode h s (areaVector v) (read u) f

theorem residual_refine (mode : Mode) (h : 2 ≤ N) (s : ℝ) (v : Area ℝ)
    (u : Values ℝ (N * N)) (k : Cell N) :
    let g := grid h s
    let t := topology s
    let z := seam h s
    let M := FV.Periodic2D.advectionModel v
    let fs := inside g t z M (selected g t z mode) (FV.upwind (dotPair v)) u
    residual g t M fs (cellIndex N k) = refResidual mode h s (areaVector v) (read u) k
```

#### Burgers

Here `M` and `F` in the signature are
`FV.Periodic2D.burgersModel (α := ℝ)` and
`FV.Periodic2D.burgersTransfer (α := ℝ)`.
The Burgers model has no variable map and always accepts the scalar
traces, so the shared lift adds no hypothesis.
The zero comparisons retain arbitrary records and seam and quantify
over every indexed topology of the same dimensions. The archive
transport compares propositions pointwise in this additional parameter
using the old comparisons at the same records and seam. Both
reconstruction paths select the same traces for any such topology.

```lean
theorem flux_refines (a : Area ℝ) (l r : ℝ) :
    FV.Instances.burgersDiagonalTransfer a l r = realFlux (areaVector a) l r

theorem traces_refine (mode : Mode) (h : 2 ≤ N) (s : ℝ)
    (u : Values ℝ (N * N)) (f : Face N) :
    let g := grid h s
    let t := topology s
    let z := seam h s
    pair g t z M (selected g t z mode) u (faceIndex N f) =
      refTraces mode h s (PeriodicMUSCL.read u) f

theorem transfers_refine (mode : Mode) (h : 2 ≤ N) (s : ℝ)
    (u : Values ℝ (N * N)) (f : Face N) :
    let g := grid h s
    let t := topology s
    let z := seam h s
    let fs := inside g t z M (selected g t z mode) F u
    fs[faceIndex N f] = refTransfer mode h s (PeriodicMUSCL.read u) f

theorem residual_refine (mode : Mode) (h : 2 ≤ N) (s : ℝ)
    (u : Values ℝ (N * N)) (k : Cell N) :
    let g := grid h s
    let t := topology s
    let z := seam h s
    let fs := inside g t z M (selected g t z mode) F u
    residual g t M fs (cellIndex N k) = refResidual mode h s (PeriodicMUSCL.read u) k

theorem tracesWith_zero (g : PeriodicMUSCL.Grid ℝ N)
    (t : FV.Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (z : Periodic.SeamData ℝ N) (u : Values ℝ (N * N)) :
    (Vector.ofFn fun f => pair g t z M (withZero g t z) u f) =
      Vector.ofFn fun f => pair g t z M (selected g t z .first) u f

theorem transfersWith_zero (g : PeriodicMUSCL.Grid ℝ N)
    (t : FV.Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (z : Periodic.SeamData ℝ N) (u : Values ℝ (N * N)) :
    inside g t z M (withZero g t z) F u = inside g t z M (selected g t z .first) F u

theorem residualWith_zero (g : PeriodicMUSCL.Grid ℝ N)
    (t : FV.Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (z : Periodic.SeamData ℝ N) (u : Values ℝ (N * N)) :
    residual g t M (inside g t z M (withZero g t z) F u) =
      residual g t M (inside g t z M (selected g t z .first) F u)
```

#### Shared interior evaluation

Add a single evaluation lemma in `Reconstruction2D`. This expresses
what the existing shared reconstruction returns on each incidence.
Its proof can unfold that module's private offset and reconstruction
helper. The signed real proofs can use the lemma and `lift_scalar`
without referencing private names.

```lean
theorem reconstruct_interior (g : Grid α N)
    (t : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (z : Mesh2D.Periodic.SeamData α N) (mode : Mode) (one : α)
    (u : Fin (N * N) → α) (f : Fin (2 * (N * N))) (side : Bool) :
    let i : Indexed2D.Incidence (2 * (N * N)) 0 := .inl (f, side)
    let k := Indexed2D.incidentCell g i
    let grad := rawGradient z u k
    let o := if side then z.offsets[f].2 else z.offsets[f].1
    reconstruct g t z mode one u k i = match mode with
      | .first => u k
      | .musclNone => u k + dotPair (scalePair one grad) o
      | .musclBJ => u k + dotPair (scalePair (barthJespersen one z u k grad) grad) o
```

The transported names retain their modules
`CFDLean.Exec.PeriodicMUSCLRefinement` and
`CFDLean.Exec.PeriodicBurgersRefinement`. The MUSCL refinement adds an
import of `CFDLean.Exec.FV.Periodic2DCompatibility` and can reuse its
transitive `Reconstruction2D`, `Fixed2DCompatibility` and `Indexed2D`
imports. The Burgers refinement already imports the MUSCL refinement.
The compatibility and reconstruction modules depend on the periodic
geometry, rates and model modules and have no imports from either
refinement module. `Indexed2DRefinement` remains downstream of both.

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
  existing rate and residual projections in order from the
  latest migration to the earliest. Keep #309, #310, the signed U2 and
  MD ledgers and their archived controls reproducible. Restrict changes
  to projection and source pins affected by this tranche. An unset
  successor digest cannot authorize a substituted input.
- Apply the new projection before `c3_pre_periodic_rate_retirement`
  checks any #310 digest. In `check_c3_periodic_rate_sources`, pass the
  projected compatibility source to `check_periodic_rate_statement`
  and project the current bytes of both #310 fixtures before comparing
  their digests. Continue with the #310 then #309 projections inside
  `c3_pre_periodic_residual_retirement`. The result map lists the
  overlapping files and pins the changed fixtures separately.
  Verify the intermediate #309 live types against the compiled
  `a20f06dc` archive for affected endpoint names. Keep the oldest
  raw type for previous signed-ledger checks, and keep the live
  compiled type separately for the new active catalog binding.
- The map disposes of all 128 names reached by the exact baseline
  declaration inventory. When the source parent stays with a
  transported type or reworked proof, its generated descendants are
  invalidated and may be regenerated as part of the new proof.
  The absence rule applies to retired parents and all their
  descendants. Resolve the legacy private `PeriodicMUSCL.noBoundary`
  by user name and retain the separate private compatibility boundary.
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
   Before that review, fill every compiled live type, axiom set,
   archive crosswalk type and successor source or fixture hash field
   reserved for qualification. An unset qualification field or an
   elaborated live type that differs from the frozen signature block
   rejects the candidate. The reviewer checks each compiled statement
   against the signature block pinned by `frozen_signatures_sha256`.
