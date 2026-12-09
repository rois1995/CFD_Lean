# MD-MUSCL-X-D periodic advection case study

The six schema version 2 cases and their settings are listed in the
[driver amendment](../../specifications/MD-muscl-exec-driver-amendment-1.md). Each series uses SSPRK3,
adaptive stepping, `T = 1/2`, `C = 1/4`, and `N = 16, 32, 64, 128`. The exact solution is sampled by the
case reader at the final time. L¹ is area weighted, and L∞ is the maximum absolute cell error.
Orders use the edge scale `sqrt(1 + s²) / N` within each series.

For a replay, run the tool once per committed study case.

```sh
python3 tools/periodic_convergence.py runs/sheared-bj \
  --case cases/advection2d-sine-cosine-sheared-bj.json --resolutions 16,32,64,128
```

The report includes the case hash and content, solver hash, actual argv and timestep and mesh digests.

## Hosted results

The [six hosted jobs](https://github.com/rois1995/CFD_Lean/actions/runs/47348776164) built
`73b267b6e6fa05d133d9e9c8c86b4f4eaa5682bf`. The table and
[full-precision CSV](Driver_Case_Study.csv) come from their study artifacts.
All 24 mesh CSV digests and binary64 `(time, dt)` word-stream digests agree with the
[former driver pins](../../benchmarks/fv2d/periodic-case-baseline.json).
The largest measured differences from the [flag study](Driver_Study.md) were about `1.554e-15` across both error norms
and `8.891e-13` across both observed orders. The respective bounds are `1e-12` and `1e-9`.

The subsequent E1E proposal merge preserved the solver and case-reader sources, toolchain, cases, and study script
byte for byte.

| Mesh | Reconstruction | N | L¹ | L∞ | L¹ order | L∞ order |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Cartesian | First order | 16 | 0.309343 | 0.6819 | — | — |
| Cartesian | First order | 32 | 0.179318 | 0.396858 | 0.787 | 0.781 |
| Cartesian | First order | 64 | 0.096702 | 0.214197 | 0.891 | 0.890 |
| Cartesian | First order | 128 | 0.0502369 | 0.111291 | 0.945 | 0.945 |
| Cartesian | Unlimited MUSCL | 16 | 0.0635291 | 0.154947 | — | — |
| Cartesian | Unlimited MUSCL | 32 | 0.0162676 | 0.0400294 | 1.965 | 1.953 |
| Cartesian | Unlimited MUSCL | 64 | 0.00408579 | 0.0100738 | 1.993 | 1.990 |
| Cartesian | Unlimited MUSCL | 128 | 0.00102239 | 0.00252215 | 1.999 | 1.998 |
| Cartesian | Barth–Jespersen MUSCL | 16 | 0.0642648 | 0.15767 | — | — |
| Cartesian | Barth–Jespersen MUSCL | 32 | 0.0171536 | 0.060014 | 1.906 | 1.394 |
| Cartesian | Barth–Jespersen MUSCL | 64 | 0.00433182 | 0.0226968 | 1.985 | 1.403 |
| Cartesian | Barth–Jespersen MUSCL | 128 | 0.00106894 | 0.00837521 | 2.019 | 1.438 |
| Sheared | First order | 16 | 0.396047 | 0.823042 | — | — |
| Sheared | First order | 32 | 0.24291 | 0.501514 | 0.705 | 0.715 |
| Sheared | First order | 64 | 0.135361 | 0.277751 | 0.844 | 0.852 |
| Sheared | First order | 128 | 0.0715424 | 0.146297 | 0.920 | 0.925 |
| Sheared | Unlimited MUSCL | 16 | 0.0841889 | 0.194566 | — | — |
| Sheared | Unlimited MUSCL | 32 | 0.0213899 | 0.0500602 | 1.977 | 1.959 |
| Sheared | Unlimited MUSCL | 64 | 0.00536606 | 0.0125926 | 1.995 | 1.991 |
| Sheared | Unlimited MUSCL | 128 | 0.00134255 | 0.00315267 | 1.999 | 1.998 |
| Sheared | Barth–Jespersen MUSCL | 16 | 0.0828488 | 0.197227 | — | — |
| Sheared | Barth–Jespersen MUSCL | 32 | 0.0224869 | 0.0730878 | 1.881 | 1.432 |
| Sheared | Barth–Jespersen MUSCL | 64 | 0.00570957 | 0.0278405 | 1.978 | 1.392 |
| Sheared | Barth–Jespersen MUSCL | 128 | 0.00140963 | 0.0103255 | 2.018 | 1.431 |

| Case file | Solver SHA-256 | Artifact JSON SHA-256 |
| --- | --- | --- |
| `advection2d-sine-cosine.json` | `e764778c32f7763521e7f42c8fed52cffc899457a636f931094de9b315ef3eec` | `781fe3d2a794a0f3062a6dfabee9eb7f8be3dddb34f7203d5c5ec69f62d4c8f2` |
| `advection2d-sine-cosine-bj.json` | `e764778c32f7763521e7f42c8fed52cffc899457a636f931094de9b315ef3eec` | `7b2199da7feb29a89b3bfd1afd210ed928421154ffe73f1262fcd2d27e00ab8c` |
| `advection2d-sine-cosine-muscl.json` | `e764778c32f7763521e7f42c8fed52cffc899457a636f931094de9b315ef3eec` | `e0f58c262d523b7cba676b9d3e2a23735114f6ea5edfbaaa107cdacbd63b1dd9` |
| `advection2d-sine-cosine-sheared.json` | `e764778c32f7763521e7f42c8fed52cffc899457a636f931094de9b315ef3eec` | `71a598d3147db00aae8e6ce7bb6a7d61b79dd08f82b3c275a3ca6bb97c498271` |
| `advection2d-sine-cosine-sheared-bj.json` | `e764778c32f7763521e7f42c8fed52cffc899457a636f931094de9b315ef3eec` | `e6d88fa51aaa04fb86ed8a98fdc33ab6a6907287868082fdbe857f273fac93b5` |
| `advection2d-sine-cosine-sheared-muscl.json` | `e764778c32f7763521e7f42c8fed52cffc899457a636f931094de9b315ef3eec` | `7c13f68409d56c7bd4de0f156f1bb0a1f74dba0404646e69b2b691d1e910061f` |

## Hosted artifact digests

[Archived workflow commands](https://github.com/rois1995/CFD_Lean/blob/d71f4cb950ea04fa178087ac6481e6473d2d7167/.github/workflows/periodic-case-study.yml).

| Artifact | SHA-256 |
| --- | --- |
| [Sheared BJ](https://github.com/rois1995/CFD_Lean/actions/runs/47348776164/artifacts/15856565151) | `4430e319dcff7f7cb6b8cf05ab9148b710f0465b24b24836cee48e133e1fef03` |
| [Sheared first order](https://github.com/rois1995/CFD_Lean/actions/runs/47348776164/artifacts/15853395157) | `6d7093f2e6439ba9e132fe30f742c6ed5892befdfefe7eae44d7cb50c0f3940b` |
| [MUSCL](https://github.com/rois1995/CFD_Lean/actions/runs/47348776164/artifacts/15852846315) | `ef08b734334c85f09aa18a6e7ca57f2ca95d3a383a81c8bc6d3ca9e28524da20` |
| [Sheared MUSCL](https://github.com/rois1995/CFD_Lean/actions/runs/47348776164/artifacts/15851746191) | `44fdb3ea3f7867e2f6e5a8bd04d7289ee4d0f09862e189950523af1fb41d1c1a` |
| [First order](https://github.com/rois1995/CFD_Lean/actions/runs/47348776164/artifacts/15851452670) | `e38acf8056c0309b038a66e605227e468b1f9ad440907c242e0aed2e1522eb7e` |
| [BJ](https://github.com/rois1995/CFD_Lean/actions/runs/47348776164/artifacts/15851431281) | `e36d50cd260ca7b71bd766406f9053255193c95e36903d79c746ac4d7834e6ff` |
