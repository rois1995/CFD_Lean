# CFD_Lean

CFD_Lean is a Lean 4 library of exact-real contracts and proofs for computational fluid dynamics.
It relates finite-volume schemes on periodic and indexed meshes to a shared executable kernel.

## Repository capabilities

CFD_Lean includes periodic Burgers and Euler finite-volume infrastructure, nonuniform 1D geometry,
reconstruction and executable refinement, and the median-dual Euler/Roe line. The
[capability map](docs/CAPABILITIES.md) records evidence and status for each scope. The
[architecture graph](docs/ARCHITECTURE-GRAPH.md) follows actual Lean imports. Start with the
[documentation home](docs/index.md) for the building blocks and contributor guides.

## Build and run

With [Elan](https://github.com/leanprover/elan) installed, run from the repository root. Lake uses the
[Lean toolchain](lean-toolchain) and [dependency pins](lake-manifest.json) recorded in the clone.

```bash
lake build
lake exe fv1d --case cases/burgers-sine.json
lake exe fv1d --case cases/burgers-sine-vanleer-smoke.json
lake exe fv1d --case cases/euler-density-wave.json --cells 4 --dump
```

Set the time policy, reconstruction and limiter in the [case file](docs/guides/case-files.md).
Use `--dump` for final cell values or `--output DIR` to save a run.
The [v0.3 upgrade guide](docs/guides/upgrade-v0.3.md) covers HLL flux selection,
reconstructed invariant-domain guards and saved-run compatibility.
[Driver amendment 3](specifications/FV1D-driver-amendment-3.md) maps older invocations to case files.

`fv1d` runs the kernel with `Float`. The refinement theorems apply to the kernel instantiated
with `ℝ`. The driver, compiler and floating-point error are outside that proof boundary.

## Find your way around

- [Architecture](ARCHITECTURE.md) and [concept-to-code map](docs/CONCEPTS.md) show where definitions and proofs live.
- [Extend the finite-volume blocks](docs/guides/block-extensions.md) or [a manifest schema](docs/guides/manifest-schema.md).
- [Theorem catalog](catalog/README.md) indexes promised results. [Specifications](specifications/) and
  [review records](reviews/) give their frozen scope and independent acceptance status.
- [Contributor guide](CONTRIBUTING.md) and [agent guide](AGENTS.md) explain the PR, milestone and verification workflow.
- [Current status](roadmap/CURRENT.md) and [next steps](roadmap/NEXT.md) track the work. [TODO.md](TODO.md) indexes the roadmap.
- [Euler and Roe checkpoints](references/Euler-Milestones.md) preserve the historical M1 replay and acceptance details.
  [Burgers B0](references/Burgers-B0.md), [B3b](references/Burgers-B3b.md), and [E0c](references/Burgers-E0c.md)
  are entry points into the Burgers contracts and proof maps. [JST1 specifications](specifications/JST1/README.md)
  map the paper statements to their implementations.

Run periodic 2D advection with `lake exe fv2d --case cases/advection2d-sine-cosine.json`.
[Periodic 2D case guide](docs/guides/case-files.md#periodic-2d-schema-version-2)

Run the fixed-mesh Euler fixture with `lake exe fv2d --case cases/fixed-euler-triangles.json --dump`.
The [indexed 2D case guide](docs/guides/case-files.md#indexed-2d-schema-version-2) lists the bundled advection, Burgers and Euler
cases. The [exact-real fixed-mesh stack](references/MD-euler-fv2d.md) has independent acceptance.

## License

CFD_Lean is licensed under the [Apache License, Version 2.0](LICENSE). See [NOTICE](NOTICE) for the copyright notice.
Contributions are accepted under the same license (Apache-2.0, section 5).
