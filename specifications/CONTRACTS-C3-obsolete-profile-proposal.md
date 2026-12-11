# C3 · Retirement of the legacy 2D arithmetic profiles

The tags `fixedEuler2D` and `periodicAdvection2D` in the internal arithmetic profile type have no construction site in the active solver, checker or contributor interfaces. The indexed drivers select their model, transfer and residual components directly. The historical branches for the two tags choose the same operations as `canonical` in both the functional and indexed updates.

## Principles compliance

Apply principles 2, 7 through 12, 14 and 18. Check the exact kernel equations for arbitrary arithmetic and states. Preserve the active profile choices and their signed arithmetic order.

## Qualification

The Lean controls compare the two tags with `canonical` for reconstruction scaling, the Rusanov transfer, residual assembly and both update paths. Qualify removal after the current proof closure has passed and the archived Euler replay has recorded the effect of deleting the two unused constructor branches. Its original compiled replay remains at the pinned revision. Accept a revised live executable closure only with the checked operation equations and paired binary64 replay.

The pre-removal controls are preserved in [`d80361c80909`](https://github.com/rois1995/CFD_Lean/blob/d80361c809095542be5087878f9386144fc08729/benchmarks/ReviewCases/C3FVDependencyClosure.lean). The candidate deletes the constructor branches and checks the active Lean environment for the retired names. The archived comparison and paired native replay must pass before the retirement is accepted.

## Euler interval closure

The [Euler closure disposition](CONTRACTS-C3-euler-profile-closure-bindings.json)
keeps the original archive fingerprint and records the exact post-retirement
closure and every changed or removed declaration. Constructor removal
changes the compiled profile and match definitions reached by the 1D path.
The same Lean operation checks run against the original and the candidate
modules. They fix the selected `.fv1d` branch for the ordered residual and
indexed gather, the centred flux and jump, and the divide-before-scale
cell update. The original Euler verdict replay and same-runner cost bound
still qualify the new closure. The disposition requires a hosted match to
the complete candidate fingerprint before acceptance.

The periodic Burgers transfer already selects a distinct arithmetic order. It averages the physical flux before projecting onto the area and divides the local speed by two. The projected transfer calls the same private Rusanov helper as the 1D path, through a scalar projection interface. The [archive disposition](CONTRACTS-C3-projected-burgers-disposition.json) pins the old C1g equality at the merged develop tree and uses the existing pointwise flux formula as the active theorem for C1g-PER. Both raw type hashes are checked. The paired native replay remains required before integration.

### Periodic stage replay

[The hosted replay](../.github/workflows/c3-periodic-stage-archive.yml) builds two native
stage observers on the same runner. The archive uses commit
`5fbc1b321eb94dd42f14ef58df51c842c0eb3ede`. Its observation fixture is
taken from a separate pinned revision, checks against the archive’s legacy
Forward Euler, CFL and SSP paths, and is compiled without changing those paths.
The live observer runs the candidate driver. Both use the same toolchain,
dependencies, case bytes and floating-point compiler flags. The temporary
Lake targets copy the driver module with only its CLI entry point renamed, so
the observer can define its own entry point. The report hashes both copies.

The comparator requires all 36 combinations of the four periodic advection
and Burgers cases, three reconstruction modes and three time integrators. It
compares each timestep word, the ordered Forward Euler inputs, the stage CFL
radius word and owning cell, and all final output words. The artifact records
both trees, the observational source and compiled executable digests, and the
complete outputs. This finite replay qualifies native compatibility on the
recorded cases. The Lean refinements supply the exact-real claims.
