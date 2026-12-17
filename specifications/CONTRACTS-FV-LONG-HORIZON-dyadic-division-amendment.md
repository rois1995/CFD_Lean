# F6 replay runtime · exact integer division on the dyadic grid

This amendment extends the [accepted dyadic performance amendment](CONTRACTS-FV-LONG-HORIZON-dyadic-performance-amendment.md) from base `c6a92d61667885fde6fa51da46234765aebeba5e`. Its sole executable change is interval division in the E1 dyadic backend. The existing [F6 contract](CONTRACTS-FV-LONG-HORIZON-proposal.md), result map and historical evidence govern acceptance.

## Principles compliance

The generic scalar interface, solvers, reconstruction, mesh and time-stepping layers remain outside the scope. The existing arithmetic backend may select the two extremal quotient corners by endpoint signs and shift the numerator or denominator before exact Euclidean division. The old rational definition remains as the specification of equality. See [claim separation](../roadmap/PRINCIPLES.md#11-exact-real-floating-point-and-optimized-results-are-different-claims), [reference mode](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added), [provenance](../roadmap/PRINCIPLES.md#14-a-formally-meaningful-run-needs-provenance), [arithmetic precision](../roadmap/PRINCIPLES.md#18-arithmetic-precision-belongs-to-the-execution-backend) and [sequencing](../roadmap/SEQUENCING.md).

## Claims and hypotheses

Prove equality of the complete result with the former implementation for every valid input interval and target precision. Include mixed precision, signs of numerators, strictly negative denominators, denominators containing zero, directed rounding, the endpoint cap and the ordered-endpoint check. Preserve all public statements, resource caps, installed rows and comparison checks. Keep the existing journal format, native words, precision ladder, witness endpoints, classifications, and failure semantics. Compare observations at equal prefixes. New executable identities and wall measurements are expected, and the same frozen deadline may expose a later measured prefix.

## Executable crosswalk and pins

Permit a single source successor at `CFDLean/Exec/E1/DyadicInterval.lean`. Its predecessor is the accepted source revision `a196647584af7e52331c71a6f14d121246c9cfc1` with SHA-256 `150aae6d7682bacf1ebccba6889cee4be70ee6ad9fa98f58a9a353b2c5412194`. Bind the exact successor revision, path and contents to this freeze. Validate the complete source chain before applying the previous projections in the historical checks.

Preserve the accepted closure ledger and its live closure at SHA-256 `c193aaf8aa73fa0f4d47b8c0cdaf9cb13c02305a09967210ab58410073d9a0da` with 2,048 declarations. Use a separate exact closure delta limited to division and reachable helper changes. Check the full digest, observed tree and declaration count before reversing the delta and applying the existing crosswalk and Euler cost check. The clean release build and all measured production replay use the live successor.

## Acceptance checks

Require independent freeze, exact-head implementation ACCEPT, Integration CI and the regenerated machine evidence, affected installed F6 matrix and paranoid comparator, historical F6 baselines, native certificate and multidimensional native controls. Verify rejection of mutated source and closure pins. Run the existing suites manually where path filters leave a check absent. Compare receipts on common prefixes and record runtime, waiting and runner use separately, including the subsequent real release gate if the change is integrated.
