# Upgrade to v0.4

The v0.4 source series extends verification around the v0.3 case-file
interfaces. Use the same `fv1d --case` and `fv2d --case` entry points
and block extension points. The existing run manifest readers retain
their older paths and keys. [Case and manifest guide for v0.3](upgrade-v0.3.md)
· [Finite-volume block extensions](block-extensions.md)
· [Manifest schemas](manifest-schema.md).

| Addition | Scope |
| --- | --- |
| Tested block compatibility | The capability matrix links model, mesh, boundary, flux, reconstruction, limiter and integrator combinations to their evidence and exclusions. |
| HO64 weighted binary64 error | Optional weighted error certificate for MUSCL van Leer or WENO-JS5 Burgers SSPRK3 against the same discrete initial and timestep words. Each method uses a matching installed record. |
| C5 scalar entropy | Exact first-order and conditional high-order Burgers results under their stated premises. The fixed native binary64 diagnostic is recorded separately. |
| MD64 periodic trajectories | Use `--md64-trace FILE` for the six-slot qualification trace or `--md64-timesteps FILE` for empirical timestep recording. Supported native routes are uniform periodic Euler 1D and fixed square Cartesian periodic Burgers and Euler 2D with Rusanov SSPRK3. |
| Qualified bundle | The private bundle pairs FP3 and both HO64 installation records with the matching executable. The two ordinary source drivers remain available from the source release. |

The old Euler p80 certificate still uses
`euler_interval_trajectory_certification`. MD64 has a separate opt-in
record. Archived graded, sheared and indexed traces keep their original
scope. Read the [periodic qualification guide](md64.md) for precise
thermodynamic and error budgets and the [qualified release runbook](qualified-release.md)
for authority verification and rollback.
