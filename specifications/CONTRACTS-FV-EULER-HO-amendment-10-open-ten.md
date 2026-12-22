# F9 · One preregistered replacement for each of the ten open shard-25 groups

This amendment follows [the frozen shard-25 proposal](CONTRACTS-FV-EULER-HO-amendment-10.md)
at 55332ae5cc77a05a4203d28860d051663edcf8f0, on local implementation
1eb6455801604a7850c254410b89d6c70e05df49, tree 2be677c592aa9533e8592ff7e664f6ce5c7bdc14.
The owner authorized these ten groups and the limited use of the replayed
original EPO negative to evidence the mean-budget rejection on its own input.
Each group has one prospective case. Keep the 32 successful pilot positives,
every mandatory original, the ten earlier prospective outcomes and their
digests. The three historical cases 13625, 20505 and 20537 remain outside
this amendment. An unsuccessful prospective case remains open after this
attempt.

## Principles compliance

Follow [block composition and coverage](../roadmap/PRINCIPLES.md#coverage-before-freeze)
and verify the recorded data through the existing driver, geometric
providers, physical boundary laws, limiters, speed selection, EulerHO
correction, tableau, native replay and independent comparators. No solver
change, theorem change, precision increase, or numerical threshold change
is proposed. Keep the full set of required visits separate from unique
credit keys, including both visits for every shared symmetry key.

## Block coverage

- Inventory: the complete frozen 42-group registry and current installed-dispatch census on 1eb6455801604a7850c254410b89d6c70e05df49. Restrict changes to the ten open groups in the pilot report. Confirm first-match ownership, without merging pressure and reflected wall realizations or replacing a speed policy.
- Cases: supersonic-blend, far-field-epo, wall-pressure-epo, wall-reflected-epo, subsonic-epo, supersonic-epo, inherited-groups
- Cover: supersonic-blend | 11033, 11289, 11321, 21401, 22841 | original 1D uniform or graded line, MUSCL or WENO, legacy or wave-bound policy, SSPRK2 or SSPRK3, fixed final target with adaptive CFL schedule and original supersonic branches, independent replay and complete frozen controls
- Cover: far-field-epo | 12889 | uniform line and far-field, original EPO Superbee and FE fixed-CFL final-time path, fractional radial factor and authenticated original mean rejection
- Cover: wall-pressure-epo | 15193 | pressure wall and symmetry, original EPO Superbee and FE fixed-CFL final-time path, fractional radial factor, no prescribed wall samples and authenticated original mean rejection
- Cover: wall-reflected-epo | 17497 | reflected wall and symmetry, original EPO Superbee and FE fixed-CFL final-time path, fractional radial factor, no prescribed wall samples and authenticated original mean rejection
- Cover: subsonic-epo | 19801 | subsonic inflow and outflow, original EPO Superbee and FE fixed-CFL final-time path, fractional radial factor and authenticated original mean rejection
- Cover: supersonic-epo | 22105 | supersonic inflow and outflow, original EPO Superbee and FE fixed-CFL final-time path, fractional radial factor and authenticated original mean rejection
- Cover: inherited-groups | all other compatible claims and native owners | their existing data, controls and thresholds

## Claims and hypotheses

### Blending data

Use density 1+x/32 at initialization and prescribe 1+(x−2t)/32 at the
west inflow. Preserve pressure 1, velocity 2, the east boundary law,
geometry, provider and clock. The slope 1/32 is the dyadic prefactor of
the frozen line recipe. A linear profile removes its six-cell plateau
without selecting parameters from the outcomes of a new campaign. At
constant pressure and velocity, Euler entropy along this contact has
second derivative gamma/rho. Nonzero neighboring density jumps give
strict Jensen slack for a genuine convex average. This explains the
choice of nonzero slope throughout the interior. It provides no assertion
about the signed native bound, direct inflow charge, or margin at later
stages. The WENO regularization parameter is fixed, so componentwise
reconstruction of the WENO states can depart from the exact contact
manifold. Apply the Jensen argument to the exact contact data. The
reregistered cases must pass the unchanged native and
independent checks. The earlier diagnoses localized the native failure
to the final update for 21401 and to flux evaluation at fixed decoded
operands for the other four. Those earlier outcomes remain refusals.

### EPO data

Use uniform density 1. Number cells 0 through 7 from west to east.
Retain the original boundary primitive data. In cells 2, 3 and 4 use
pressure 1/512 and velocities v+a, v and v−a, respectively, with
a=1/4 and the original baseline v in {0, 1/4, 2}. Elsewhere use pressure
1 and velocity v. Breakpoints in x are 1/4, 3/8, 1/2 and 5/8. The first
two and last three cells have the original boundary primitive state
(density 1, velocity v and pressure 1).
This retains the intended characteristic regime in the boundary stencil
at the first visit. The actual driver must still report the required
boundary visits. Walls may read no prescribed data. Verify sampled
data, transfers and clocks independently using the established oracles.

For the conserved variables, the internal energy in the three
central cells is a²/16 at gamma=3/2. With the uniform line and
componentwise Superbee, differences at cell 3 yield exact nodal
states U3 ± theta L/2, where L is Superbee applied to the two
neighbor differences. At theta=1 a node has strictly negative
pressure for each of the three baseline velocities. At the dyadic
trial theta=1/8 both pressures are positive and all coordinates
are within the interval of the two neighboring means and the central
mean. The preregistered record independently calculates these signs
with exact rational arithmetic. The first FE stage has no inherited
entropy ceiling during radial selection. The result motivates a
nontrivial radial factor without fitting a parameter to the new cases.
It makes no claim that the selected factor passes later subcell,
boundary, CFL or mean checks. Require the recorded cell-3 factor to
be strictly between 0 and 1 and retain all other positive controls.

### Original EPO mean rejection

The existing negative receipt for each EPO group binds its original
case digest, executable digest and exact tuple, including incidence 1
at the first FE visit, exit 2, entropy-budget-exceeded and guarantee
false. The independently reviewed diagnostic uses the same case bytes
through DriverProbe.lean with Lean's run mode and an instrumented
overlay on source 9bf35b3d87fe0404f82f51aea4ba9eb80df39b2c. It locates
the EPO mean guard and proves the stored-state residual strictly
positive. Exact update with the decoded transfers has a negative
residual in all five cases. This distinguishes the native guard
rejection from violation by the exact update. Bind the group index,
case and executable digests, branch ownership, guard, location,
profile and diagnostic digest together. The rejection evidences
mean-over-budget only.
It supplies neither an active factor nor a positive trajectory.
The positive supplies active-radial-factor only through its own
complete independent replay. Publish this combined negative control
only after both roles and all required visits have independently
verified, without changing role-local controls. Reuse an existing
receipt only under verified equality of tree, executable, environment,
case bytes and applicable contract. A different candidate needs its
own applicable replay and independently checked original-role receipt
before credit. Retain the five original EPO negative case files and
their signed diagnoses.

## Executable crosswalk and pins

The old registry digest remains
47d211cf63bf14c95a54e754ea389485e5d0d51242a51e3aed244ebafef5470c.
The ten-case register shard25-open-ten-preregistered.jsonl has SHA-256
962f540b8abd2755f3669274d5733ab33836889d59cd82182042446e7848b1d1.
Generator prepare-shard25-open-ten.py has SHA-256
a638eb84c96974b0448aa90b7f50fb23b39250f19d88633c55a4a8b7d4fc2bea.
The prior role, independent audit and diagnostic evidence manifest
SHARD25-42-EVIDENCE-SHA256SUMS has SHA-256
6dc7a3238c5669f00bbd8be21a62691f6d41e5530a592f54ac2c035bb2891e7d.
SHARD25-OPEN-TEN-FREEZE-v2-SHA256SUMS has SHA-256
10afc24b2c9947c22d6a677c0a1ac6daee0599456095c1dc033e1643c0d69cb7.
It pins the five individual guard diagnoses and receipt digests by
group, the underlying diagnostic manifest
db86930aecc8373affcf00ccdc22acb1a13ef4223d5641d6f361eb04c8ab9546,
the guard summary 1c43781fcd9f1c0ea17c6c44473d6cad5c1a07c91f5a5324f71439d43c1867af
and the original pilot summary 05dcbdf76754d295a70176b9c7f9657b0204859f6a40f91f47717321492860c3
used to select the ten groups. DriverProbe.lean and the diagnostic
manifest AMENDMENT-9-DIAGNOSTIC-SHA256SUMS are included. The compiled
overlay loaded through LEAN_PATH is pinned by
DERIVED-PROBE-OBJECTS-SHA256SUMS,
7d969417661c66d073b1a849d753b024f0f195f9412b4a025231d4b8f3763a34.
The local pilot must use the exact installed fv1d from run 51037405801
on e6ed39d4d3fdb0a3e1b7cea68451dbf6ccd38114. Its SHA-256 is
0069f08b63714fdc6b41be88276ee2d6a39b0745eed1c26344e609f0c9f6b42d.
Record output bytes, runtime, insufficient output, nonzero exits,
guards and first failing obligation. Use at most two workers, 4 GiB,
no swap and the existing per-case and workflow limits.

## Acceptance checks

Check every positive against its own decoded initial words, original
route, transfer, clock, ledger, required control set and replay.
Fail a boundary-regime change or missing required visit. Require a
rejection test for each of the following EPO mutations: swap in the
receipt from another group, replace the guard, use a different binary,
omit either role, change the cell-3 factor to exactly 0 or 1, or leave
a fractional factor at a different cell only. Attempted credit prior
to independently matching the two roles must fail. Retain existing
trace mutation and stencil controls. Both phases and their artifacts
are independently reviewed before covered keys may be joined.
Do not rerun the previous 32 positives or the five authenticated
negative roles on the identical local product. In cumulative CI run
the applicable checks under exact candidate binding. The 90 percent
high-order activity threshold, convergence thresholds and all
previous mandatory negatives remain in force. No new recipe may be
evaluated for a failing group under this amendment.
