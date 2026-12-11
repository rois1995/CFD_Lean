# C3 · Disposition of two unused arithmetic profiles

The tags `fixedEuler2D` and `periodicAdvection2D` in the internal arithmetic profile type have no construction site in the active solver, checker or contributor interfaces. The indexed drivers select their model, transfer and residual components directly. The historical branches for the two tags choose the same operations as `canonical` in both the functional and indexed updates.

## Principles compliance

Apply principles 2, 7 through 12, 14 and 18. Check the exact kernel equations for arbitrary arithmetic and states. Preserve the active profile choices and their signed arithmetic order.

## Qualification

The Lean controls compare the two tags with `canonical` for reconstruction scaling, the Rusanov transfer, residual assembly and both update paths. Qualify removal after the current proof closure has passed and the archived Euler replay has recorded the effect of deleting the two unused constructor branches. Its original compiled replay remains at the pinned revision. Accept a revised live executable closure only with the checked operation equations and paired binary64 replay.

The pre-removal controls are preserved in [`d80361c80909`](https://github.com/rois1995/CFD_Lean/blob/d80361c809095542be5087878f9386144fc08729/benchmarks/ReviewCases/C3FVDependencyClosure.lean). The candidate deletes the constructor branches and checks the active Lean environment for the retired names. The archived comparison and paired native replay must pass before the retirement is accepted.

The periodic Burgers transfer already selects a distinct arithmetic order. It averages the physical flux before projecting onto the area and divides the local speed by two. The candidate binds these choices directly to the shared Rusanov transfer. The [archive disposition](CONTRACTS-C3-projected-burgers-disposition.json) pins the old C1g equality at the merged develop tree and uses the existing pointwise flux formula as the active theorem for C1g-PER. Both raw type hashes are checked. The paired native replay remains required before integration.
