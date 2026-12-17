# F6 replay runtime · integer operations on the existing dyadic grid

This amendment scopes a performance change to the executable dyadic primitives. The baseline is `ed7ff3cc9687ae8faba9d058a56cd12dadde0db8`. Preserve the [F6 contract](CONTRACTS-FV-LONG-HORIZON-proposal.md), [its result map](CONTRACTS-FV-LONG-HORIZON-results.json) and the [accepted U5 interval backend](../reviews/KERNEL-UNIFY/U5-Generic-Interval-Acceptance.md).

## Principles compliance

The change is in the existing E1 dyadic execution backend. It uses the same fixed-grid interval type and proves equality with the old rational evaluation before the result is consumed by the generic `Scalar` instance. It adds no model, mesh, numerical method, or copy of a shared layer. See [arithmetic precision](../roadmap/PRINCIPLES.md#18-arithmetic-precision-belongs-to-the-execution-backend) and [sequencing](../roadmap/SEQUENCING.md).

## Claims and hypotheses

Keep the exported result and failure types and all existing public theorem statements. For every integer endpoint, precision and rational input, including mixed or zero precisions, prove equality of the old and new results for each replaced primitive. The equivalence includes floor of negative values, outward ceiling, endpoint limits, the ordered-endpoint check and all existing failures. Preserve precision order, interval classification, staged journal bytes and digest binding, and the per-row resource limits and six concurrent campaign jobs. Wall deadlines may expose a later measured prefix or give way to a terminal outcome already permitted by the frozen matrix.

## Executable crosswalk and pins

Permit an exact successor of `CFDLean/Exec/E1/DyadicInterval.lean` from SHA-256 `17741b8c3fb0e8b3f94f5ed80cedee383cfdd806a84ad1d910b2a9f668f9d4b7` only. Scope replacements to rational floor/ceiling normalization, the endpoint-bound comparison, multiplication on a common power-of-two denominator, and addition and subtraction with a common precision. Other operations continue through their existing definitions. Freeze historical files, archived evidence, bindings and their predecessor hashes. An historical source projection may accept the reviewed successor only at the one exact path, pinned commit and file SHA-256. A changed byte, foreign path, or wrong revision must fail the checks. The gate builds and checks the live implementation. Its successor binary requires new evidence generated from that binary.

## Acceptance checks

Review this scope before editing the active pinned source. Check the Lean equalities and axiom inventory, the historical pin and mutation controls, the installed F6 matrix and its paranoid comparator, the triggered certificate and multidimensional native controls, and Integration CI with newly regenerated evidence. Compare observed F6 staged words, margins, classifications, and attempts on equal replay prefixes across baseline and candidate. Report separately the replay cost, prefix reached before the frozen limit, and promotion critical path. Independent implementation ACCEPT is valid only for the exact integrated candidate.
