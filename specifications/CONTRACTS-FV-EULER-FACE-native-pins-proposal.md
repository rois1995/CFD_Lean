# F7 — Euler face verification native source amendment

Freeze the permitted source transition from
`7a2d615d07cfe7fc27af63d0b5497e696cf0f5b7` before editing the native
entry points. The existing [MD64](CONTRACTS-FV-MULTIDIMENSIONAL-native-pins.md)
and [F6](CONTRACTS-FV-LONG-HORIZON-native-pins-proposal.md) source
identities remain dependencies of this review.

## Principles compliance

Apply [principles 7, 10, 11, 14, 17 and 18](../roadmap/PRINCIPLES.md)
and [sequencing sections 10, 13 and 14](../roadmap/SEQUENCING.md).
The entry points dispatch the opt-in and verify evidence. The new
feature uses the existing model, ordered faces, reconstruction,
transfer, scatter, rate calculation and tableau. Put the face
preparation, metadata and source bindings in new modules. The existing
proofs and dispatch alternatives retain their semantics.

## Exact predecessors and permitted edit sites

| Source | Predecessor SHA-256 | Allowed change |
| --- | --- | --- |
| `FVMain.lean` | `b66074cb6ca7b7301fdad1c1eb68c0a4d48027b69392219031117467bd8c2a8d` | Import the F7 module. Extract the optional policy, dispatch the guarded first-order Euler path and `--f7-verify` or `--f7-face-check`, and bind the actual stage records. |
| `FV2Main.lean` | `a3088f1f93ac54869c7b7d0405a4972dec9911119ee5a7321c9f98066876112d` | Route the equivalent opt-in on the square periodic Cartesian path and bind the area-coefficient and rate records. |

Use the existing `Physics.guarded` and `HighOrderNative.Prepared`.
Their consumers and types in `FV1DUnifiedDriver.lean` stay at
`5493147b8f2928a1b0950cf5fdd7044dfbe354af9f719a656c8bc1f6d4b119a1`.
The optional F7 key is extracted and validated in a new module before
calling the existing decoders. Preserve the SHA-256 of the entire
original case, including that key. The only removed field in the
legacy input projection is `scheme.rusanov_speed`. Preserve
`CaseFile.lean` at `696bbb9765e111d79f20c7ab2d1d42f40dacecca0040978206d98c224a7be939`,
`CaseFile/Schema.lean` at `6741416b2ebf19f95f7af7467e7aff356202f3d3d97c706b6112d743685571a7`,
and `CaseFile/Planar.lean` at `759913581b5d3b71d5a38e9b8f743a2b601c3cde8bed5f8bc34fbd69809b1058`.
Other case inputs and the sampled thermodynamic errors stay historical.
Use `fv1d` and `fv2d` for the verifier. `lakefile.toml` stays at
`4ff287cfc9eefa15e2408f5b5dc56f42883cc89a26cb31bfdecaa78588cc8534`.
Preserve the accepted toolchain, Lake dependency manifest and all
prior theorem statement pins.

During implementation add a specific transition in `scripts/verify.py`.
It must bind the independently reviewed source revisions and exact
successor bytes, then pass the exact archived predecessor bytes to the
historical source checks. Keep the MD64, F6, BLK-HO, FP2, FP3 and HO64
pin maps and decision checks. It must reject a modified covered byte,
foreign source SHA, unauthorized parser edit or added native target.
No unknown live file is projected to a historical version. Record the
source revision and digest for each edited path outside the checked
source and confirm it with an independent statement and cumulative
implementation review. A change to another pinned file requires a
scoped reviewed amendment first.

Test both defaults against the base using state and time words, schemas,
active branches and refusal outcomes. Verify the opt-in's actual
coefficient and flux words at both drivers and independently compare
legacy and explicit endpoint transfers on identical inputs. The
explicit stage-rate controller can choose different timesteps. Check
that malformed, conflicting and unsupported options are refused and
that the historical replay and selected-bin qualification conditions
remain scoped to the unchanged definitions.
