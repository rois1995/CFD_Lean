# C3 · One Burgers restart checker and rational tableau

The restart checker now uses the same canonical periodic step and tableau for the rational centres as the dyadic path. The historical entry point, shared entry point and restart entry point call the same checker. The checker validates the same ordered native words, domain tests, coefficients, rejection index and weighted-L1 prefixes as before. Its soundness proof casts the same rational step proven equal to the explicit former stage formula.

## Principles compliance

Apply principles 2, 9–12 and 18 of the [repository principles](../roadmap/PRINCIPLES.md). Preserve the accepted U3 and U5 E1W-B signatures and source records. The equivalent stage formula is retained in the statement of `ratStep_eq_stages`. The historical compiled replay still builds the immutable U5 comparison baseline. Use the paired full prefix and rejection controls against that executable before accepting the migration.
