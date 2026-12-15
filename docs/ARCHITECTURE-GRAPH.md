<!-- Generated file. Edit its sources and rerun python3 scripts/generate_import_graph.py. -->
# CFD_Lean architecture graph

An arrow points from the importing layer to the layer it depends on. Layer edges summarize direct imports between distinct layers.

The module graph contains 574 modules and 1469 direct imports from the library, entry points, verification, benchmarks and tooling. The generator checks that the mathematical layers have no direct imports from Exec.

[Architecture guide](../ARCHITECTURE.md) · [GRAPHML](generated/graphs/imports.graphml) · [DOT](generated/graphs/imports.dot) · [JSON](generated/graphs/imports.json) · [Layer data](generated/imports.json) · [Mermaid source](generated/imports.mmd)

```mermaid
flowchart TD
    n_0["Foundations"]
    n_1["Physics"]
    n_2["Geometry"]
    n_3["Discrete"]
    n_4["Entropy"]
    n_5["Schemes"]
    n_6["Time"]
    n_7["Exec"]
    n_8["Papers"]
    n_9["Verification"]
    n_10["Benchmarks"]
    n_11["Entry points"]
    n_12["Library"]
    n_13["Tooling"]
    n_10 --> n_3
    n_10 --> n_11
    n_10 --> n_7
    n_10 --> n_5
    n_10 --> n_9
    n_3 --> n_2
    n_3 --> n_5
    n_3 --> n_6
    n_4 --> n_3
    n_4 --> n_0
    n_4 --> n_2
    n_4 --> n_5
    n_4 --> n_6
    n_11 --> n_7
    n_7 --> n_3
    n_7 --> n_4
    n_7 --> n_11
    n_7 --> n_1
    n_7 --> n_5
    n_7 --> n_6
    n_0 --> n_1
    n_2 --> n_3
    n_2 --> n_0
    n_2 --> n_5
    n_12 --> n_3
    n_12 --> n_4
    n_12 --> n_7
    n_12 --> n_0
    n_12 --> n_2
    n_12 --> n_8
    n_12 --> n_1
    n_12 --> n_5
    n_12 --> n_6
    n_8 --> n_3
    n_8 --> n_4
    n_8 --> n_0
    n_8 --> n_2
    n_8 --> n_1
    n_1 --> n_0
    n_5 --> n_3
    n_5 --> n_2
    n_5 --> n_1
    n_5 --> n_6
    n_6 --> n_5
    n_13 --> n_7
    n_13 --> n_12
    n_13 --> n_9
    n_9 --> n_4
    n_9 --> n_11
    n_9 --> n_7
    n_9 --> n_12
    n_9 --> n_8
    n_9 --> n_5
```

## Imports between layers

| Importing layer | Imported layer | Direct module imports |
| --- | --- | ---: |
| Benchmarks | Discrete | 6 |
| Benchmarks | Entry points | 14 |
| Benchmarks | Exec | 110 |
| Benchmarks | Schemes | 2 |
| Benchmarks | Verification | 2 |
| Discrete | Geometry | 1 |
| Discrete | Schemes | 4 |
| Discrete | Time | 1 |
| Entropy | Discrete | 2 |
| Entropy | Foundations | 1 |
| Entropy | Geometry | 1 |
| Entropy | Schemes | 3 |
| Entropy | Time | 1 |
| Entry points | Exec | 24 |
| Exec | Discrete | 9 |
| Exec | Entropy | 4 |
| Exec | Entry points | 10 |
| Exec | Physics | 1 |
| Exec | Schemes | 16 |
| Exec | Time | 2 |
| Foundations | Physics | 1 |
| Geometry | Discrete | 2 |
| Geometry | Foundations | 1 |
| Geometry | Schemes | 1 |
| Library | Discrete | 24 |
| Library | Entropy | 6 |
| Library | Exec | 66 |
| Library | Foundations | 3 |
| Library | Geometry | 11 |
| Library | Papers | 1 |
| Library | Physics | 8 |
| Library | Schemes | 32 |
| Library | Time | 4 |
| Papers | Discrete | 9 |
| Papers | Entropy | 5 |
| Papers | Foundations | 3 |
| Papers | Geometry | 18 |
| Papers | Physics | 1 |
| Physics | Foundations | 1 |
| Schemes | Discrete | 15 |
| Schemes | Geometry | 3 |
| Schemes | Physics | 5 |
| Schemes | Time | 3 |
| Time | Schemes | 2 |
| Tooling | Exec | 1 |
| Tooling | Library | 2 |
| Tooling | Verification | 1 |
| Verification | Entropy | 2 |
| Verification | Entry points | 2 |
| Verification | Exec | 92 |
| Verification | Library | 2 |
| Verification | Papers | 86 |
| Verification | Schemes | 6 |
