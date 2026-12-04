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

The [six hosted jobs](https://github.com/rois1995/CFD_Lean/actions/runs/47337860690) built
`f8ddc49559a4fd80bebfcc85c7d057b513244cf3`. The table and
[full-precision CSV](Driver_Case_Study.csv) come from their study artifacts.
All 24 mesh CSV digests and binary64 `(time, dt)` word-stream digests agree with the
[former driver pins](../../benchmarks/fv2d/periodic-case-baseline.json).
The largest measured differences from the [flag study](Driver_Study.md) were about `1.554e-15` across both error norms
and `8.891e-13` across both observed orders. The respective bounds are `1e-12` and `1e-9`.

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
| `advection2d-sine-cosine.json` | `2758888fab6b7c2dfa7448ea255d3a6779a5b6405bd09b513dc5b3e301c3173a` | `9e9c9df345aa2098e33385b3033ea4ab081a1c76d958f0b89fd232b416b32e50` |
| `advection2d-sine-cosine-bj.json` | `2758888fab6b7c2dfa7448ea255d3a6779a5b6405bd09b513dc5b3e301c3173a` | `513c5f99ec066889cf202b92d0cc4005fbfefb96fbd864c722eb62563ebb7393` |
| `advection2d-sine-cosine-muscl.json` | `2758888fab6b7c2dfa7448ea255d3a6779a5b6405bd09b513dc5b3e301c3173a` | `0135faf81771b369290cbb385a8fb4d77882e95ecbbf1269b73b1126618542f1` |
| `advection2d-sine-cosine-sheared.json` | `2758888fab6b7c2dfa7448ea255d3a6779a5b6405bd09b513dc5b3e301c3173a` | `6f16e644602e711a56da79427bf5563d1185193f47aed706e34d26cc9be69554` |
| `advection2d-sine-cosine-sheared-bj.json` | `2758888fab6b7c2dfa7448ea255d3a6779a5b6405bd09b513dc5b3e301c3173a` | `7668e792353e7b9168ea935231ef96d0023489cfb2d78ccced84acb925ef5ef8` |
| `advection2d-sine-cosine-sheared-muscl.json` | `2758888fab6b7c2dfa7448ea255d3a6779a5b6405bd09b513dc5b3e301c3173a` | `6950b21a8a576a2cfadba5c32e5f00a64544cfd53806bbb4dc0ef3c4528eb2db` |
