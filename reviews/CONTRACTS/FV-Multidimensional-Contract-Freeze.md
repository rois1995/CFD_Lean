# Independent freeze of Cartesian Burgers and Euler certification

Claude Opus 5.5 at medium effort returned **FREEZE** in a fresh read-only
review of [proposal #360](https://github.com/rois1995/CFD_Lean/pull/360).
Session `8703f996-15a4-46a2-931d-0d52ce564c5b`. The original verdict SHA-256
is `ec6e132266e5ad29184f3524aca5bb9b069d2e81483b4eb0013a273bd0f99cfd`.
The [scope](../../specifications/CONTRACTS-FV-MULTIDIMENSIONAL-proposal.md)
and [result map](../../specifications/CONTRACTS-FV-MULTIDIMENSIONAL-results.json)
are frozen at the revisions below.

| Binding | SHA |
| --- | --- |
| Develop base | `cdb77305a63c9221f4708a3e59f3194253ca7d6a` |
| Reviewed proposal | `64524786682efd8a28818b32fc800f47ac5dbb38` |
| Reviewed proposal tree | `a111d748cf2fe14be9e27f5282ec5e8749b819de` |

The verdict covers MD64-B, MD64-E1, MD64-E2, MD64-E-ENT and MD64-RUN. It
covers four staged implementation PRs and all nine native routes. The two
prior versions received changes required for the native bindings, audits
and controls. The final review confirmed their resolution and independently
verified representative rectangular entropy identities, the scalar fallback
bound, quadrature normalization, the two distinct Euler refusals and the
contact and CFL fixtures. The freeze record authorizes implementation under
[standing authorization](../Standing_Authorization.md). An independent
cumulative acceptance verdict is still required on the implementation.

## No-copy checklist

- [x] Principles compliance checked against the exact proposal head. The
  generic layers, cited principles, sequencing and design decisions cover
  all five result IDs.
- [x] Each model and mesh uses its existing capability or mesh instance.
  The implementations must reuse their limiter, reconstruction, lift,
  transfer, scatter and time blocks. No no-copy exception was requested or
  approved.

| Design decision | Disposition |
| --- | --- |
| Ordered component and geometric interval relation | Approved with the equality witnesses on reused existing paths. |
| Expose private native FV2 bindings and the WENO side selection | Approved with old wrappers and equality of states and replay bytes. |
| Face entropy on signed incidences with cell measures | Approved with the C5 accepted type bindings intact. |
| Method-scoped MD64 record | Approved with E1E p80, HO64 and FP3 retained. |
| Frozen precision families and independent oracle | Approved at the precisions named in the contract. |
| Guarded shadow and relational wrappers | Approved with equality to the shared blocks. |

See the exact-contract conditions for source and raw-type amendments if an
accepted scope changes. Actual native and real trace binding and the
required control outcomes remain part of the future acceptance. The exact
contact uses exact primitive velocity and pressure. The native case
certifies the actual rounded conserved words. The 2D WENO rational fixtures
require the proved transverse reduction with exact Gaussian quadrature,
including cancellation of translated transverse transfers.
