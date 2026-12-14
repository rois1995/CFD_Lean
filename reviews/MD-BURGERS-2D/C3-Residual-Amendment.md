# MD-BURGERS-2D periodic residual amendment

The original experiment, freeze and accepted result map remain available at
their pinned revisions. This amendment covers only the compiled statements of
`CFDLean.Exec.Mesh2D.PeriodicBurgers.residualWith_zero` and
`CFDLean.Exec.Mesh2D.PeriodicBurgers.residual_refine`.

The [retirement contract](../../specifications/CONTRACTS-C3-periodic-residual-retirement-proposal.md)
replaces applications of the retired wrappers with the same oriented
`Mesh2D.scatter`, the same scalar operations in the same order and the empty
boundary transfer vector. The real reference residual, premises and conclusion
of the refinement are preserved by definitional equality.

The [binding record](../../specifications/CONTRACTS-C3-periodic-residual-retirement-results.json)
identifies the pinned archive, each original type and each replacement. The
[kernel replay](../../benchmarks/C3PeriodicResidualArchive.lean) checks an
`Eq.refl` witness and a transport of each original proof at the archive and
compares the transported type with the active compiled type. The original
signed B0–E0c scope is outside this amendment.
