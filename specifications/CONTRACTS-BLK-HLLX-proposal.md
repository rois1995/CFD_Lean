# CONTRACTS BLK-HLLX · Executable Burgers HLL

**Decision requested.** Freeze an executable first-order Burgers HLL option for
`fv1d` and `fv2d` on a periodic line, a generated periodic 2D grid, and a
fixed indexed 2D mesh. The baseline is `develop` at `ceff2a932eea11eedc6077ef891e4969882df914`, the merge of
PR #325. The accepted BLK-EXT theorems already cover the exact-real transfer.
This package connects the executable transfer, case selection and exact-real
path to them. [Result map](CONTRACTS-BLK-HLLX-results.json) ·
[BLK acceptance](../reviews/CONTRACTS/BLK-Acceptance.md)

## Principles compliance

The new transfer is an instance of `NumericalTransfer`. Keep the existing
`Model`, `Mesh`, `CellIndex`, lift, face-pair selection,
`cellRateSums`, scatter, `advanceFV` and Shu–Osher interpreter. The
line and diagonal Burgers models keep their existing physical fluxes. Dispatch
chooses the transfer and its rate together. The geometry and boundary conditions
enter through the existing mesh and exterior contracts. This applies principles
3–8, 10, 16 and 17 and the sequencing for model capabilities, boundaries and CFL.
[Principles](../roadmap/PRINCIPLES.md) ·
[Models and capabilities](../roadmap/SEQUENCING.md#5-extensible-pde--physical-model-capability-architecture) ·
[Boundary conditions](../roadmap/SEQUENCING.md#6-boundary-condition-framework) ·
[CFL policy](../roadmap/SEQUENCING.md#10-variable-timestep--cfl-policy)

The same arithmetic-polymorphic formula serves both drivers and the real
refinement. Its branch test is a strict signal-speed comparison, supplied by
`LT` and `DecidableLT`. The current `Scalar` already supplies `max`, and
`Scalar.min` derives `min` with `max` and negation. The generic change adds
no arithmetic class field. The manifest separates real theorem provenance from
the Float certificate status, applying principles 1, 2, 11, 12, 14, 15 and 18.
[Principles](../roadmap/PRINCIPLES.md) ·
[Machine arithmetic](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic) ·
[Run provenance](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode) ·
[Convergence](../roadmap/SEQUENCING.md#23-accuracy-convergence-and-error-estimates)

## Claims and hypotheses

### BLK-HLLX-KERNEL

Define a shared HLL transfer for `α` with `Scalar α`, `LT α` and
`DecidableLT α`, parametrized by the area projection `p : A → α`.
Compute `v = p(a)`, `sL = min 0 (min (v*L) (v*R))`,
`sR = max 0 (max (v*L) (v*R))`, and
`f_a(u) = v * Scalar.burgersFlux u`. With `sL < sR`, use
`(sR*f_a(L) - sL*f_a(R) + sL*sR*(R-L))/(sR-sL)`. The other branch
returns zero without division. Export the rate `max (-sL) sR` from the same
two signal speeds. On the native path, check the projections, traces and
signal speeds before reduction. Reject a nonfinite signal gap or transfer on
the nonzero branch. Generic definitions contain only the scalar operations,
projection and branch.

### BLK-HLLX-REFINE

On real arithmetic, prove equality of the executable and accepted transfers
at every area and trace pair for the line projection `a ↦ a` and the diagonal
projection `(ax, ay) ↦ ax + ay`. Prove the corresponding rate equalities to `burgersHLLRate`, and prove
`burgersHLLRate a L R = |p(a)| * max |L| |R|` over the reals. This is
the diagonal or line Rusanov face radius for the same projection. The equality proof covers coincident speeds explicitly,
using `sL ≤ 0 ≤ sR` to relate the strict branch to the accepted equality
branch. Show real equal-state consistency, antisymmetry under negating the
area and exchanging traces, and zero transfer and rate in the degenerate
case. The comparison target is the accepted BLK-EXT definition.
[HLL](../CFDLean/Exec/FV/Contracts/Blocks/Extension/HLL.lean)

### BLK-HLLX-PATH

Instantiate the same executable reconstruction, trace and transfer arguments
over `ℝ` in the shared first-order step and interpreter. Use the transfer and
rate equalities to apply `burgersHLL_periodicLine_mem`,
`burgersHLL_periodicGrid_mem` and `burgersHLL_indexed_mem`. Keep their
hypotheses on positive measures and closure, selected traces, exterior data in
`[lo, hi]`, an initial field in that interval, convex tableau blends, and
nonnegative timestep and CFL at each actual Forward Euler input. The rate in
the CFL is evaluated at the same face pair as the transfer. With area already
included in the projection, require
`dt * (Σ_{k ∈ contrib c} burgersHLLRate(a_k,L_k,R_k)) ≤ volume(c)`.
The bridge covers the step and tableau used by each supported driver path.
For generated 2D, instantiate `Periodic.generate h (fun n => (n : ℝ)) shear`
with `h : 2 ≤ N` and `q = 1/N`. Its volumes are `q²` and its oriented
areas are `(q,-shear*q)` and `(0,q)`, exactly those of `realMesh h shear`.
The scheduler and the generated-grid theorem take the same physical
`dt`. Unit scheduler scale applies to the already normalized rate.
[Generated mesh](../CFDLean/Exec/PeriodicMesh2D.lean) ·
[Real mesh view](../CFDLean/Exec/PeriodicMUSCLRefinement.lean)
[Accepted path theorems](../CFDLean/Exec/FV/Contracts/Blocks/Extension/Paths.lean)

### BLK-HLLX-DRIVER

Accept optional `scheme.flux` with values `"rusanov"` and `"hll"` for
Burgers. Omitting it selects Rusanov on Burgers. The existing model-specific
default still applies to other equations. On Euler and advection, reject
either explicit flux value at `$.scheme.flux` because this field is scoped to
Burgers. The indexed allowed keys in `$.scheme` become
`["reconstruction","flux"]`. Reject unsupported HLL/reconstruction
combinations at decode time. This batch proposes
`first-order` with the already supported FE/SSPRK2/SSPRK3 schedules on
periodic paths, and FE on indexed 2D.

The indexed decoder currently supports advection and Euler. Add diagonal
Burgers using the existing scalar field layout, prescribed scalar exterior
values and the shared indexed assembly. Provide fixed and CFL-controlled FE
through the shared scheduler and its stage guard, including the explicit
fixed timestep path. A new indexed Burgers case uses the existing diagonal
Rusanov transfer by default, or HLL when requested. Its guarded default
Rusanov route uses the diagonal Burgers flux and indexed mesh contracts
with `firstOrderRun_mem`, and records `BLK-HLLX-DRIVER`, `BLK-INST` and
`BLK-PATH` as conditional exact-real provenance. HLL runs use the
canonical arithmetic profile.

The indexed Burgers Rusanov route uses the BLK-INST contract rate of its
diagonal transfer at every occurrence. Prove that the selected executable
rate equals the contract rate over `ℝ` and bind the resulting guarded
path theorem under BLK-HLLX-DRIVER. This route uses the checked cell-rate
reduction with normalization factor one, unit scheduler scale and
`0 < cfl ≤ cfl_max ≤ 1` under CFL control. Each explicit fixed step
uses the unit limit.

For HLL, form the occurrence-counted sum of the selected HLL rate at each cell
and reduce `sum / volume` over cells for planning. On the new path, call the
existing checked cell-rate reduction with normalization factor one, and pass
unit scheduler scale for this already normalized rate. The legacy reduction
can divide by twice the volume, and the scheduler can divide by a separate
mesh scale. Both factors are accounted for at this interface. Re-evaluate the
same bound on every actual FE input, including intermediate SSP stages and
each fixed-step input. For the opt-in HLL path require
`0 < cfl ≤ cfl_max ≤ 1` under CFL control. For explicit fixed indexed
timesteps, check against the unit limit on each step. Record the attaining
cell and handle all-zero rates through the existing zero-rate scheduling
branch. Report invalid rates with the HLL-specific step, stage and cell
diagnostic. The current scheduler's Float CFL tolerance of `1e-12` is part
of the native diagnostic. The real theorem uses the inequality exactly.
On a uniform periodic line the new occurrence sum can yield twice the
legacy maximum-face CFL for the same timestep. Document the normalization
in the case-file guide. Exercise the actual HLL signal function and distinguish
the reduction through the cell sum and volumes, since the real face rates
of HLL and Rusanov are identical.

The HLL output names `hll` and lists `BLK-HLLX-REFINE`,
`BLK-HLLX-PATH` and `BLK-EXT` as conditional exact-real refinement IDs.
Reserve legacy Rusanov IDs, including the current `refinementIds` results
and `MD-BURGERS-2D-*`, for their existing routes. Set the Float certificate
status to `"unavailable"` with reason `"requires-rusanov-flux"` for HLL.
The newly introduced indexed Burgers Rusanov route uses status
`"unavailable"` with reason `"unsupported-indexed-burgers"`. Dispatch all
certificate reporting for these paths before entering the legacy collector
or the direct interval, stage and trajectory certificate emitters. The
existing witness index carries no flux field. Test both the default
manifest and each supported certificate-request entry point.
`CertificateSelection.Witness` stays at its current scope.

## Executable crosswalk and pins

| Path | Existing entry point | Proposed binding |
|---|---|---|
| Periodic 1D Burgers | `FV1DUnifiedDriver.burgersPhysics`, its shared periodic FE assembly and tableau | Select the canonical HLL transfer and same-face rate, then relate the real step and stage guard to the line theorem. |
| Generated periodic 2D Burgers | `FV2Driver.burgersPhysics` and `runPeriodicModel` | Select diagonal HLL, using the existing generated mesh and periodic boundary, and bind to the periodic-grid theorem. |
| Indexed 2D Burgers | `CaseFile.Indexed`, `indexedRun`, `Fixed2D.firstOrderStep` and the shared scheduler | Add scalar Burgers decoding and use the existing indexed scatter and boundary realization. Bind the real route with positive volumes, closure and fixed exterior data. |
| Provenance | Shared case schema, output manifest and existing certificate selection | Emit real claim IDs as refinement provenance and explicitly select the unavailable Float outcome for the new paths. |

Default Rusanov keeps its accepted arithmetic profiles, field layout and
omitted-field serialization. Adding the opt-in dispatch requires the reviewed
compatibility crosswalk and CI comparison below. The type audit compares each
old pretty and raw theorem record to the same record at baseline. New
declarations carry their own result IDs and pins.
[1D driver](../FV1DUnifiedDriver.lean) · [2D driver](../FV2Main.lean) ·
[Periodic Burgers adapter](../FV2Burgers.lean) ·
[Case-file guide](../docs/guides/case-files.md) ·
[Numerical-flux guide](../docs/guides/numerical-flux.md)

## Acceptance checks

- Bind the kernel identities and real path theorems in the result map and
  catalog. Check the trusted statements, standard axioms and the additive
  raw-type inventory against the baseline. Verify the Float manifest outcome
  separately from the real theorem binding.
- Replay BLK (g) through the native transfers. On unit area with `L=1, R=2`,
  HLL gives `1/2` and Rusanov `1/4`. Replay BLK (d) through a native
  binary64 test harness with the exact dyadic input, forced signals `(1,2)`, unit widths
  and `dt=1/8`. It must compute `(15/8,33/16,17/16)`. The harness exercises
  the formula outside the production signal hypotheses. The case schema uses
  Davis signals. [Existing controls](../references/CONTRACTS-BLK.md)
- Exercise equal states, reversed orientation, coincident speeds, invalid
  selections, variable cell measures, prescribed boundary data and an actual
  later-stage CFL failure. Check that the selected rate reaches both planning
  and stage evaluation and that the manifest names the selected flux. On a
  periodic two-cell line of widths `(1/2,1)` with traces `(1,2)`, the
  incident sum is `4` in each cell. The maximum normalized rate is `8`,
  so the initial planned timestep at unit CFL is `1/8`. This distinguishes
  the new normalization from the legacy factor of two and an extra width
  division.
- Add a runnable HLL case to `cases/` for each of the three mesh families.
  With first order and Forward Euler, measure convergence in periodic 1D and
  generated periodic Cartesian 2D at shear zero, to `T=0.1` with target
  CFL `0.4` and per-direction levels `64,128,256`. Use the exact characteristic
  cell averages for `0.5 + sin(2*pi*x)`. The diagonal 2D case starts
  independent of `y`, so the 1D characteristic reference applies in each row.
  Report the volume-weighted L1 errors and observed orders on successive
  levels. Expect an order near one. The slopes are measured evidence and
  the required replay must complete and publish the measurements. [Characteristic reference](../tools/convergence.py)
- Build the baseline and candidate with the same toolchain. Enumerate the
  existing case files and compare their baseline and candidate acceptance,
  diagnostics, stdout, snapshots, histories and output serialization byte for
  byte on their existing paths. Keep build-identifying provenance such as the
  executable hash in the comparison report as a separately identified build
  input. Publish the machine-readable CI diff, including the case list and the
  exact fields compared.

The independent freeze applies to the exact proposal-and-result-map revision.
The freeze reviewer completes the Principles and no-copy checklist. The
implementation starts with the shared transfer and refinement, followed by
driver, schema and native evidence PRs into `develop`. Each PR binds its
claims, passes Integration CI and receives an independent statement review.
The combined integrated revision, evidence, and exact theorem bindings go to
the independent acceptance reviewer.
[Milestone workflow](../CONTRIBUTING.md#milestone-workflow)
