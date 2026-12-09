# MD-BURGERS-2D hosted implementation evidence

The [hosted study and continuity run](https://github.com/rois1995/CFD_Lean/actions/runs/47407568804)
built implementation `470565134d6c319e24a2ea53b8adbd077f6615a2`. The [Integration CI run](https://github.com/rois1995/CFD_Lean/actions/runs/47411948328)
provided the native regressions, exact controls, audit and regenerated evidence.
[Contract freeze](Contract_Freeze.md) · [Proof and replay map](../../references/MD-burgers-2d.md)

| Study provenance | Value |
| --- | --- |
| Runner | `Linux-7.0.0-1020-azure-x86_64-with-glibc2.43`, image `20261129.15.1` |
| Toolchain | `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` |
| Shock executable SHA-256 | `cadc0b4e0759efc8518915953e6ceeeff79874de27a0bdabcb371a229ebd98b3` |
| Raw theorem types SHA-256 | `2efb2f44442bea36d8752601e65b8a2087d0d1d202ef84c74315c40d12c01d50` |
| Full-precision study CSV SHA-256 | `a5a6a2939121b0b9b92fc081a529560f2e14e3259fe8ec61af430844fba7c536` |

## Hosted controls

- The frozen rational oracle and production Lean replay cover signed and zero projected seam transfers,
  constants, conservation, relabeling, zero factors and fresh SSP limiting. The exact speed controls pin
  per-cell rates, speed and effective CFL on constant, coincident-incidence and nonconstant limited inputs.
- The native suite covers the three spatial modes and integrators on both mesh families, all clock policies,
  a stage-2 CFL stop, the study shear constant, and rejected certificate flags. It checks analytic
  initialization to `5e-15` and compares a nonconstant FE update with the independently evaluated
  rational reference to `2e-13` per cell. The latter tolerance covers native binary64 operation order and rounding.
- The [continuity job](https://github.com/rois1995/CFD_Lean/actions/runs/47407568804/job/145302095350)
  built the pre-Burgers driver at `47cd8d6a946a412fd47059b58bbd6e4ded658cd7` and the candidate. Console bytes and every
  saved file matched for eight periodic advection cases and four indexed triangle and patch fixtures.
  Both executables used the same case paths, command arguments and revision environment for the comparison.
  Pre-Burgers executable SHA-256 `82286be6c3c23afa4d4c5c29d6731889b87abca05c12c7b93573fb27238b0a58`, candidate SHA-256 `cadc0b4e0759efc8518915953e6ceeeff79874de27a0bdabcb371a229ebd98b3`.
- The verifier records 24 public theorem bindings for the six IDs. Existing raw types remain pinned and
  all 819 inherited raw types match the base, and the new bindings use only the permitted Lean axioms.

## Empirical smooth self-comparison

Each committed `cases/burgers2d-sine*.json` uses SSPRK3, adaptive planning CFL `1/4`, stop CFL 1 and
final time `1/8`. The hosted jobs ran `N = 16, 32, 64, 128` and measured the coarse error against the
volume-weighted restriction of the next finer grid. Orders use the longest edge
`q√(1+s²)`. [Full-precision results](Study.csv).

| Mesh | Reconstruction | Coarse N | Edge scale | L¹ | L∞ | L¹ order | L∞ order |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Cartesian | first-order | 16 | 0.0625 | 0.02003017 | 0.0361858 | — | — |
| Cartesian | first-order | 32 | 0.03125 | 0.01141949 | 0.02245392 | 0.8106771 | 0.6884563 |
| Cartesian | first-order | 64 | 0.015625 | 0.006154688 | 0.0127387 | 0.89174 | 0.8177495 |
| Cartesian | barth-jespersen | 16 | 0.0625 | 0.008688139 | 0.01755309 | — | — |
| Cartesian | barth-jespersen | 32 | 0.03125 | 0.003055912 | 0.01229504 | 1.507444 | 0.5136485 |
| Cartesian | barth-jespersen | 64 | 0.015625 | 0.0008911269 | 0.004813938 | 1.7779 | 1.352787 |
| Cartesian | none | 16 | 0.0625 | 0.00575861 | 0.01825668 | — | — |
| Cartesian | none | 32 | 0.03125 | 0.00146693 | 0.00606188 | 1.97292 | 1.590587 |
| Cartesian | none | 64 | 0.015625 | 0.0003653365 | 0.001673418 | 2.005502 | 1.856968 |
| Sheared | first-order | 16 | 0.06987712 | 0.016046 | 0.02823653 | — | — |
| Sheared | first-order | 32 | 0.03493856 | 0.008829554 | 0.01682207 | 0.8618012 | 0.7472076 |
| Sheared | first-order | 64 | 0.01746928 | 0.00464666 | 0.009153884 | 0.9261465 | 0.8778993 |
| Sheared | barth-jespersen | 16 | 0.06987712 | 0.007100593 | 0.01518304 | — | — |
| Sheared | barth-jespersen | 32 | 0.03493856 | 0.002381412 | 0.007767085 | 1.576122 | 0.9670157 |
| Sheared | barth-jespersen | 64 | 0.01746928 | 0.0006574573 | 0.003344866 | 1.856848 | 1.215425 |
| Sheared | none | 16 | 0.06987712 | 0.004004545 | 0.01117171 | — | — |
| Sheared | none | 32 | 0.03493856 | 0.001002985 | 0.003284357 | 1.997338 | 1.766168 |
| Sheared | none | 64 | 0.01746928 | 0.0002506408 | 0.0008683107 | 2.000607 | 1.919328 |

| Smooth case | Executable SHA-256 | Runner image |
| --- | --- | --- |
| `burgers2d-sine` | `cadc0b4e0759efc8518915953e6ceeeff79874de27a0bdabcb371a229ebd98b3` | `20261129.15.1` |
| `burgers2d-sine-bj` | `cadc0b4e0759efc8518915953e6ceeeff79874de27a0bdabcb371a229ebd98b3` | `20261129.15.1` |
| `burgers2d-sine-muscl` | `cadc0b4e0759efc8518915953e6ceeeff79874de27a0bdabcb371a229ebd98b3` | `20261129.15.1` |
| `burgers2d-sine-sheared` | `cadc0b4e0759efc8518915953e6ceeeff79874de27a0bdabcb371a229ebd98b3` | `20261129.15.1` |
| `burgers2d-sine-sheared-bj` | `cadc0b4e0759efc8518915953e6ceeeff79874de27a0bdabcb371a229ebd98b3` | `20261129.15.1` |
| `burgers2d-sine-sheared-muscl` | `cadc0b4e0759efc8518915953e6ceeeff79874de27a0bdabcb371a229ebd98b3` | `20261129.15.1` |

The study tool checks a replay of these measurements to `1e-12` absolute in the norms and `1e-9` in
the observed orders. The reported rates are empirical.

## Empirical shock-forming run

The [shock case](../../cases/burgers2d-shock-sheared-bj.json) used shear `1/2`, N = 64, Barth–Jespersen
MUSCL, SSPRK3, adaptive planning CFL `1/4`, stop CFL 1 and final time `3/4`. Its first characteristic
crossing is at `0.4244131816`. The hosted shock artifact contains VTK cell data and SVG
renderings of the saved means with a common color scale.
[Shock job](https://github.com/rois1995/CFD_Lean/actions/runs/47407568804/job/145302095930) ·
[VTK and SVG artifact](https://github.com/rois1995/CFD_Lean/actions/runs/47407568804/artifacts/15882135193)

| Frame | Step | Time |
| --- | ---: | ---: |
| Before | 200 | 0.4181899540 |
| After | 220 | 0.4600963926 |
| Final | 358 | 0.7500000000 |

The pre- and post-crossing frames are a qualitative comparison. The following SHA-256 digests identify
the files from the hosted artifact. Its provenance records both the sampling time and saved step.

| File | Step | Time | SHA-256 |
| --- | ---: | ---: | --- |
| `before.svg` | 200 | 0.41818995402626374 | `2d5509c1cb95ca9ab0b047a987aeeb8716c5e71d54ac6fdeb1f5b17bbdebfb18` |
| `before.vtk` | 200 | 0.41818995402626374 | `0df25389373fa4a3f804aa4687fd668005b61bf9feffe85406b334b85c734c9c` |
| `after.svg` | 220 | 0.4600963925893913 | `23c45e3366c97191aa1e25698e24884d1fddb8cf0f275ca1232b3e5b29c3abe2` |
| `after.vtk` | 220 | 0.4600963925893913 | `a4355243d10a97f74dcfe427a924f0eb694c59869bb13a3465e2ae60a040602c` |

## Replay commands

```sh
lake build fv2d caseCheck
python3 scripts/test_fv2d_burgers.py -v
python3 tools/burgers2d_study.py runs/burgers2d --revision "$(git rev-parse HEAD)"
python3 scripts/replay_fv2d_continuity.py BASELINE_FV2D .lake/build/bin/fv2d 47cd8d6a946a412fd47059b58bbd6e4ded658cd7
```

[Independent implementation acceptance](Implementation_Acceptance.md).

## Hosted artifact digests

[Archived workflow commands](https://github.com/rois1995/CFD_Lean/blob/d71f4cb950ea04fa178087ac6481e6473d2d7167/.github/workflows/periodic-burgers-study.yml).

| Artifact | SHA-256 |
| --- | --- |
| [Sheared sine](https://github.com/rois1995/CFD_Lean/actions/runs/47407568804/artifacts/15882205721) | `9cee82977ec730b1a557cb5a49e7ba64a3735bc7183bbfebf0c492fcec74c229` |
| [Sheared BJ shock](https://github.com/rois1995/CFD_Lean/actions/runs/47407568804/artifacts/15882135193) | `06beb306853e0d398c6d6032cd166408e216df8d9d0564f576a80d0ef297d3c3` |
| [MUSCL sine](https://github.com/rois1995/CFD_Lean/actions/runs/47407568804/artifacts/15882071268) | `a7335691f20f65679114651b51dc26d9b2a5b6df7a2dbc9cb218ec06eb0de19f` |
| [Sheared MUSCL sine](https://github.com/rois1995/CFD_Lean/actions/runs/47407568804/artifacts/15881483061) | `5061fef8b8a6732efb7616f76a06e087ccb5682496cfbcea498bcd6c1ef9599c` |
| [First-order sine](https://github.com/rois1995/CFD_Lean/actions/runs/47407568804/artifacts/15881388282) | `87e733485a0de5cba0181d13ba0e0876d1fe531496ad1aa54dfe1180360e2198` |
| [BJ sine](https://github.com/rois1995/CFD_Lean/actions/runs/47407568804/artifacts/15880594697) | `6efda06f6551fd2370a16b67359a30d995212f14788b4b6c0d7222df395e51fe` |
| [Continuity](https://github.com/rois1995/CFD_Lean/actions/runs/47407568804/artifacts/15880573827) | `710b99a1822a660ad002ee22566207603693779ff84d37ae77af66203de9df38` |
| [Sheared BJ sine](https://github.com/rois1995/CFD_Lean/actions/runs/47407568804/artifacts/15880264455) | `20f0ce6964f592911ed92f3d5893de295383fd372c1fe84a09986c5390d44c9a` |
