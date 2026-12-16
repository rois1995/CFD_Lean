# F6B · Segment composition support

The segment fold uses the existing MD64 trajectory checker for each
batch. It passes the verified enclosure of the last step to the
following batch. Its success theorem equates the report with a check
over the flattened observation list, including the order of its
decoded timestep words. Applying the existing one-step refinement then
gives the enclosed final reference value and all six checked slots of
every step from the original condition.

| Declaration | Scope |
| --- | --- |
| `CFDLean.Exec.FV.Contracts.LongHorizon.certifySegments_flatten` | On success, the flattened sequence has exactly the same report. |
| `CFDLean.Exec.FV.Contracts.LongHorizon.flattenSegments_sound` | Given original inclusion and the route's sound one-step refinement, the result preserves its decoded timestep order, all local slot conclusions and final inclusion on the same real trajectory. |

The small controls in the [verification module](../CFDLean/Verification/FVLongHorizon.lean)
exercise continuation, a swapped batch and a falsely reset starting state.
Native phase cursors, case and executable identities, checked precision
transitions and the packed-driver entry points are subsequent components.
The fold assumes these runtime observations are delivered in the validated
order. It proves the numerical composition at a fixed relation and uses
no hash property as a mathematical hypothesis.

[Contract and public acceptance matrix](../specifications/CONTRACTS-FV-LONG-HORIZON-proposal.md).
