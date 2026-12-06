# U1 native driver integration evidence

The [independent freeze](https://github.com/rois1995/CFD_Lean/pull/153#issuecomment-7448420478)
approves the E1E and inherited MD-BURGERS-2D 1D driver scopes at
`4400083fcc99bb8fc6a847ec32db318102ef5fdf`. The active binding ledger records the source revision
and digest of each of the five protected paths. The original E1E and MD-BURGERS-2D historical
revision checks still verify the former driver bytes.

## Driver witnesses

| Previous declaration | Integration witness |
| --- | --- |
| `FV1DDriver.burgersRadius` | `FV1DDriver.burgersRadius_eq_legacy` identifies the complete shared face reduction, including ties and invalid-speed errors. |
| `FV1DDriver.eulerRadius` | `FV1DDriver.eulerRadius_eq_legacy` identifies the same reduction with the legacy Float endpoint speed. |
| `FV1DDriver.stages` | `FV1DDriver.observedStep_eq_legacy` identifies the observation order and short-circuiting. `eulerStages_eq` and `burgersStages_eq` connect the pure schedule to the historical selectors. |
| `FV1DDriver.burgersStageFE` | `FV1DDriver.stageMesh` fixes the WENO widths before executing the shared tableau. |

`FV1DDriver.burgersPhysics_step_eq_legacy` and `FV1DDriver.eulerPhysics_step_eq_legacy`
connect the live FE and blend fields to the historical steps for all reconstruction, mesh and
time selectors. Their FE witnesses compose `periodicPhysics_fe_eq` with the historical generic
profiles. Their blend witnesses use equal-size arrays, and the step proofs establish that FE and
blend preserve the driver's cell count at every stage. The 1D stage replay compares the live
bindings and tableau against the historical dispatch over the selector matrix. The 2D stage
replay compares the shared observing schedule to the historical steps used by both importers.

The advection case uses the canonical profile, an upwind flux, and one finite signed velocity.
The real reference theorem `advectionFaceSpeedMaximum` identifies the reduction with the absolute
velocity on nonempty meshes. Native controls compare the plans for both signs and verify the
constant-state, zero-speed and periodic translation cases.

## Native replay and provenance

The Integration CI replay builds the frozen baseline and the candidate separately on the same
runner. It records both source revisions, executable digests, invocation arguments, exit codes and
file counts. Ordinary manifests, snapshots, diagnostics and console streams are compared as bytes.
In a certificate-enabled manifest, `executable_sha256` must match that run's actual binary. The
replay verifies both identities independently and compares every remaining byte using the same
placeholder for that field. This comparison preserves differences in the checker outputs or in
any other provenance field. The independent implementation review includes this treatment of
build-specific identity.

The list of accepted names in an invalid `model.name` diagnostic includes `advection` after the
schema extension. The ordinary parser replay covers missing required fields and invalid expressions.
