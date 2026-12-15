# CFD_Lean

CFD_Lean develops finite-volume methods in Lean. It connects mathematical claims about numerical schemes to executable kernels and records the evidence for each step. Start with the periodic one-dimensional Burgers and Euler schemes or follow the separate median-dual Euler/Roe line.

| To find out… | Start here |
| --- | --- |
| Which capabilities exist and what evidence supports each one | [Capability map](CAPABILITIES.md) |
| Which Lean layers and modules depend on each other | [Architecture graph](ARCHITECTURE-GRAPH.md) and [interactive graphs](graphs.md) |
| How to build, run a case and validate a change | [Getting started](getting-started.md) |
| What changes when upgrading an existing case or consumer | [Upgrade to v0.4](guides/upgrade-v0.4.md) and [v0.3 migration](guides/upgrade-v0.3.md) |
| Where to extend a solver capability or saved-run schema | [Finite-volume blocks](guides/block-extensions.md) and [manifest schemas](guides/manifest-schema.md) |
| Where new physics, discretization or proofs belong | [Building blocks](concepts/overview.md) and the contributor guides |
| How a path inherits mathematical and machine guarantees | [Composable guarantees](concepts/composable-guarantees.md) |
| How to qualify a periodic Euler or Cartesian Burgers trajectory | [Periodic trajectory qualification](guides/md64.md) |
| How to assemble or install authenticated native bundles | [Qualified release](guides/qualified-release.md) |
| How a claim moves from proposal to reviewed result | [Trust chain](concepts/trust-chain.md) and [proposal to acceptance](guides/proposal-to-acceptance.md) |

The site header identifies the release or development revision. Links to repository artifacts are pinned to that commit. Repository access may be required to open them.
