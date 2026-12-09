# MD-MUSCL-X-D periodic scalar advection study

The six series were run in [Periodic scalar study CI](https://github.com/rois1995/CFD_Lean/actions/runs/46853736141)
on `fe060af9f1efa66d34559115bb7ab73288e769c6` against the
[benchmark frozen with MD-MUSCL-X](../../specifications/MD-muscl-exec-proposal.md#native-driver-and-empirical-validation)
at `8585f8006b93be9bacb14a7dce0fbd50daf78127`.
Each job built `fv2d` from the pinned revision and ran one mesh and reconstruction series.
The executable sources, pinned build inputs and study code match the review candidate.

All runs used binary64, SSPRK3, velocity `(1, −1)`, `T = 1/2` and `C = 1/4`.
Cartesian cells have shear zero and sheared cells use `s = 1/2`. The reference is the
closed-form transported cell mean evaluated in binary64, including its sinc factor.
L¹ is the sum of absolute cell-mean errors weighted by cell area. L∞ is the largest
absolute cell-mean error. Each order compares the row with the preceding resolution
in the same series using `h = sqrt(1 + s²) / N`.

[Full-precision results](Driver_Study.csv)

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

Across the finest pair, first order gives empirical orders of 0.920–0.945 in both norms.
Unlimited MUSCL gives orders of about 2.00 in both norms. With Barth–Jespersen limiting,
the L¹ order is about 2.02 and the L∞ order is 1.43–1.44. The lower L∞ rate is consistent
with loss of accuracy near smooth extrema. These are empirical observations on this sweep.

Maximum absolute integral drift across the final snapshots was `3.89e-14`.

## Replay and provenance

Build `fv2d` under the [Lean memory cap](../../docs/LEAN_PERFORMANCE.md#6-run-lean-under-a-memory-cap),
then run the frozen sweep with the study defaults.

```sh
python3 tools/periodic_convergence.py /tmp/md-muscl-x-d-study --revision "$(git rev-parse HEAD)"
```

All six CI jobs reported solver SHA-256 `915002151606003823236fedfeb61cf8a8209ed0a5adaeb05f61bb9eba22f232`.

| CI job group | CSV SHA-256 | JSON SHA-256 |
| ---: | --- | --- |
| 0 | `7197f55cfa4bb7dd49852e9ef501e370b8a8d3409527e1f42bef9967831b0cd9` | `bbbff6fd315fbe4380d0c95fcfbf23a493d67cbc3d4a0daae021b04e44135000` |
| 1 | `d1e3514a97fb779c9b00363f44d2e202e88c017d3da154b1e8c210730aae3c19` | `3650f0cb5ed42f6efcfd15e18cf29fa1dec7fd23a9ce82c6764fdea449a95673` |
| 2 | `e5df8cd840525855d0fc76647f92359de98acf61e2828b4fe437cf467181bea2` | `ad571fdfb7cd0d7fd2600df1eb749b70fbe8f4568e02da5a7f6f251e8ecb26d1` |
| 3 | `12ea19ee6f13b6dd5131a49afdf603d8955957c1dc145156e4b6bc5b28a5f3b0` | `235d03a1418d998f3badceb5b443b86e15b8b743ac22f6dcd4eb0f62d3381d9e` |
| 4 | `c88a7b0b6d793796290c3c8baa3f45cbcfba3f4b07f1c0b1c102b660816a1b23` | `e71ccef3da16b3f18dd86dde33d40753cd722d20565f74445d9d7c02afa8423b` |
| 5 | `bc8308c2c705db81b37db576696b8ef4c20782679145a2ff59a690c441f3f611` | `717bd4a0308a2926d2e8e1f4afa48beba254bb5e04baa2444d83c5ab4b265755` |
