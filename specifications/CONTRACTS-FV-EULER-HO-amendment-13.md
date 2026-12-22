# F9 · Apply the sheared replay partition to Cartesian SSPRK3

Request an independent technical freeze on #431 head
`26083c2b289cb8beefb7a8784149e83991d2f8a1`, tree
`49931c1f6915d859e9e49bafd1e323cb5c0e7343`. Reuse the
[parity partition](CONTRACTS-FV-EULER-HO-amendment-12.md) of
the sheared SSPRK3 replay for the Cartesian SSPRK3 group.

The Cartesian monolith reached its timeout in the first
[#428 F9 attempt](https://github.com/rois1995/CFD_Lean/actions/runs/51037405801),
head `e6ed39d4d3fdb0a3e1b7cea68451dbf6ccd38114`. Its first
attempt's Cartesian artifact 17544287798 has SHA-256
`7fc2fcc0eee753702a24fb02558409c15a092a8439ae599174590b559b07efd0`
and 606 complete receipts. The group reached its deadline again
on [#430](https://github.com/rois1995/CFD_Lean/actions/runs/51122923190),
head `134ca4b24a831c8f1fb27662f6a19a8d945b2863`, tree
`ab00bfa9973f0b495747e1a9b1750c7df7d25dc3`. In #430 job
157887656521 occupied 60 min 27 s and preserved 606 receipts
and 608 traces. The partial ZIP is artifact 17582006294,
SHA-256 `51c42f44c4714127ba5bb9a1492b9bd9afbe031f4af6fc37d41f8e5df301baba`.
The #430 sheared job also timed out. Its separate partial
evidence remains in artifact 17581112982.

Both sheared A12 shards have passed on #431, with 640 receipts
in total, in 30 min 14 s and 30 min 35 s. This is measured
evidence for the sheared workload. The corresponding Cartesian
duration is a forecast until its own exact workflow runs.

## Principles compliance

Apply [block composition](../roadmap/PRINCIPLES.md#block-composition-and-conflicts)
in the shared development verification runner. Generalize the existing
alias table to associate each shard with its full group and parity.
Declare only the two planar SSPRK3 groups. The installed binaries,
per-case runner, numerical data and [result map](CONTRACTS-FV-EULER-HO-results.json)
stay on their existing paths.

## Block coverage

- Inventory: 26083c2b289cb8beefb7a8784149e83991d2f8a1, derive the Cartesian SSPRK3 rows with rows and name_for from scripts/check_f9_periodic_reconstruction.py. Compare the ordered even and odd slices to the full group. Independently recheck the existing sheared slice members and aliases.
- Cases: periodic-cartesian-ssprk3-0, periodic-cartesian-ssprk3-1, existing-sheared-split, inherited
- Cover: periodic-cartesian-ssprk3-0 | Cartesian SSPRK3 even source positions, fixed-dt and cfl-fixed-final | 320 unique cases and their original checks and replay with exact revision binding
- Cover: periodic-cartesian-ssprk3-1 | Cartesian SSPRK3 odd source positions, cfl-fixed-steps and cfl-adaptive-final | 320 unique cases and their original checks and replay with exact revision binding
- Cover: existing-sheared-split | both frozen A12 aliases and exact source memberships | identical ordered lists, artifacts and aggregate requirements
- Cover: inherited | all other callers including the original full Cartesian group in the all-groups runner | preserve original cases, checks and single invocation

## Claims and hypotheses

The Cartesian groups have disjoint memberships whose union is
the original 640 source rows. Each new job runs the same capture,
replay and negative commands for its assigned cases, with two
workers, the 60-minute job timeout, the existing pressure and
state checks, 4 GiB without swap and the existing per-case
deadline. The geometry result must be green across the matrix
and the overall coverage job must verify the combined cases.
The default development invocation runs the original full
groups once. The max F9 workflow job count rises from 747 to 748.
The required installed trajectories, replays and negative controls
per attempt are unchanged.

## Executable crosswalk and pins

The existing A12 alias dispatcher takes the canonical group and
parity from one shared table. Select with the same stride-two
slice and exact count check. Add the Cartesian aliases
`periodic-cartesian-ssprk3-0` and `periodic-cartesian-ssprk3-1` to
the workflow in place of its full Cartesian SSPRK3 job. The
existing sheared aliases still select the same geometry and
tableau. Keep the aliases out of the default `GROUPS` loop.
Keep distinct installed artifacts for the two new jobs and the
existing revision comparison before aggregate coverage.

The frozen plan has SHA-256
`5159a673041d9e151d9431f13fa536f65f2ddcfcacfe46f063d76930c81d7afc`
and uses the A12 JSON encoding recipe with
`group = periodic-cartesian-ssprk3`. Implement on a new branch
`feat/f09-ci-cartesian-partition` stacked on #431. The active
#431 run continues on its exact head.

## Acceptance checks

Check the ordered slices, both 320-member counts, disjoint
union and one scheduling per alias. Independently confirm the
unchanged per-case runner, exact sheared assignments and default
all-groups invocation. The frozen job limits and all forms of
per-case evidence remain applicable. Require both Cartesian
shard jobs and the combined coverage result on the actual
candidate. Record runtime, runner-minute, artifact bytes and
retained coverage separately from the prior timeout evidence.
