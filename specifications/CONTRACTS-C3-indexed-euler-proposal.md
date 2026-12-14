# C3 · Indexed Euler transfer

Remove the indexed Euler dependency on the executable 1D transfer as part of the [C3 retirement inventory](CONTRACTS-C3-proposal.md#initial-inventory). The historical indexed path stays reproducible at `6c152fb928e5e8174b06a8237b97d0cf05723d55`. Use the original materialization comparison base `e0834eff1d0cee6e33f6b0fe566702376b15e5d7` for the hosted indexed replay.

## Principles compliance

Apply principles 2, 9, 11, 12 and 18 of the [repository principles](../roadmap/PRINCIPLES.md). Use one oriented Euler model and the existing shared Rusanov transfer. The legacy bridge used the central term `(1 / 2) * (F(l) + F(r))` and the dissipative coefficient `speed(l,r) * (1 / 2)`. The shared transfer has that same operation tree. Keep the existing wave-speed, pressure, normal momentum, state storage and scatter operations. The active call can drop the `.fixedEuler2D` profile selection since that branch already reduces to the ordinary shared Rusanov transfer.

## Evidence and bounds of the claim

1. Keep the exact statements and allowed axioms of `Mesh2D.Euler.flux_refines`, `Mesh2D.Euler.euler_step_refines` and `FV.Fixed2D.eulerStep_refines` together with the existing indexed balance results. The [Lean closure check](../benchmarks/ReviewCases/C3FVDependencyClosure.lean) rejects a reference to `FV1D.face` through declaration types, bodies, implementation links or compiler simplification links.
2. Run the existing hosted indexed materialization comparison against the archived baseline and the independent binary64 oracle. The replay compares saved cells, individual interior and boundary transfers and native case output, including the two indexed Euler geometries and the larger cost fixture. Keep the original paired performance threshold and inputs. Preserve the active theorem raw-type pins.
3. Keep the old exact materialization digest and bind the successor to exact digests for `Euler2D.lean`, `Euler2DRefinement.lean` and `FV/Fixed2DCompatibility.lean`. Reject unexpected edits to the active or archived source. Preserve the reference name `Mesh2D.Euler.flux` through the migration for its cited statements. The finite-volume 1D transfer, previous whole-step definitions, and the unused fixed-Euler profile constructor have their own remaining C3 obligations.
