# Fully discrete periodic Burgers entropy

The [frozen C5 contract](../specifications/CONTRACTS-C5-ENTROPY-proposal.md)
and [result map](../specifications/CONTRACTS-C5-ENTROPY-results.json) name the
discrete local balance, the global inequality and their assumptions.

- The [first-order proof](../CFDLean/Entropy/Scalar/FullyDiscrete.lean) adds
  the exact quadratic time remainder to the accepted B4 cell identity.
  The explicit CFL bound is sufficient. The [array binding](../CFDLean/Exec/FV/Contracts/Entropy/FirstOrder.lean)
  checks the same shared periodic Rusanov profile used by the driver.
- The [SSP proof](../CFDLean/Entropy/Scalar/SSP.lean) uses convexity at
  the actual blends and the FE CFL on each input. The [tableau binding](../CFDLean/Exec/FV/Contracts/Entropy/SSP.lean)
  uses the shared schedule and labels each refusal with its FE output slot.
- The [flux criterion](../CFDLean/Entropy/Scalar/FluxCriterion.lean) derives
  the exact total entropy change from one conservative set of periodic
  transfers. The [shared-face adapter](../CFDLean/Exec/FV/Contracts/Entropy/SharedFaces.lean)
  obtains those transfers from the existing MUSCL and WENO profiles.
  The [checked variant](../CFDLean/Exec/FV/Contracts/Entropy/HighOrder.lean)
  accepts a whole high-order FE action when its criterion holds or uses
  the checked conservative first-order fallback when possible.

The C5 tests exercise exact rationals and compare the shared high-order
transfers with a separate rational oracle. The machine replay measures
the entropy change and the arithmetic defect from the ordinary fv1d
outputs at the same saved timestep, including their sign. The checked
high-order callback is selected within the exact execution interface.
Its theorem covers global entropy and conservation on the real
profile. The original fv1d selectors keep their ordinary output format.
See the [C5 workflow](../.github/workflows/c5-entropy.yml) for the artifact
and the replay commands.
