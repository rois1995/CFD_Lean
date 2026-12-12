# FP3 SSPRK3 production implementation acceptance

The accepted development build attests weighted L1 error against the exact discrete Burgers trajectory for the
periodic implicit uniform mesh with first-order reconstruction, Rusanov transfer and SSPRK3. The compiled replay
covers five certified prefixes for each independent shadow producer of the shared run and all
20 trusted-record, truncation and rejection controls. The dedicated record requires the
right binary digest, method, theorem, scientific revision and runtime environment.

| Binding | Exact value |
| --- | --- |
| Reviewed head | `0e72aed15663f3a4b610f1ebb31bd58fca9519f7` |
| Reviewed tree | `a8cdad9ddb6eea518301874d7b458cfa39f9e163` |
| Tested merge | `59f3a75e2df7f9a1f11ee2bfde2bc028abb509e9` |
| Develop base | `9b32816f14b8ed3b628e162d1d52e4207ee8beb2` |
| Scientific revision | `4db9bb6f594b1ecadd8029caeb97aa899fb1ecd2` |
| Independent Opus 5.5 medium verdict | `ACCEPT` |
| Verdict SHA-256 | `d88dc350985d9f1f2fdd46f95dca9faa6de95961703a722ee47dc2074989ec6e` |
| Re-review dossier SHA-256 | `d1856b953069c113112fb1184a69d7a1befbc87bca9f7bae18f1049a84d742fd` |
| Full integration dossier SHA-256 | `005631e94335912ed5f7b7f6b68e9d3a7772814aef8bf03351e09a57fcb10020` |
| Executable SHA-256 | `bd099bacea5d7b7823fd59bcf1cc442c33c92a31726dc3ef2e21da12f9c9e09e` |
| Native replay SHA-256 | `4b80d7afb0ad023e06ff44eea4337df9e5e59421c44555672d037affd6e549c1` |
| Native artifact SHA-256 | `a6149c9f4c1b72b1c4501e3df989fd6f72129114aa722bccd72617c2e71e4f4b` |
| Elaborated Forward Euler callback type and axioms SHA-256 | `aa77930c897fca0fb5bb8d08da97ba46eedde6369c66ae5e8fecbc832f7dee5b` |

| Qualified comparison | Hosted run | Comparator log SHA-256 |
| --- | --- | --- |
| `FP2-run` | [Hosted pass and six-kernel log](https://github.com/rois1995/CFD_Lean/actions/runs/49025754499/job/150799257602) | `8d5dbf8f0e1fc4d68ca49bf85b402162b4495e9325b6ba6f6f35c979473213b3` |
| `FP3-blend` | [Hosted pass and six-kernel log](https://github.com/rois1995/CFD_Lean/actions/runs/49025754499/job/150799257652) | `fb2464b79e6afffee182dd5f81ece1e871324d77089de195899f9b98a8420378` |
| `FP3-step` | [Hosted pass and six-kernel log](https://github.com/rois1995/CFD_Lean/actions/runs/49025754499/job/150799257597) | `44b65a67362671225cc44ba3a0a25abc825a17bb24358d0e02bbbea4604994bb` |
| `FP3-trajectory` | [Hosted pass and six-kernel log](https://github.com/rois1995/CFD_Lean/actions/runs/49025754499/job/150799257588) | `9b107b01ca3ac95000a43308c610a3f4cc5fe245a385f7933d9a865c40bd14c0` |
| `FP3-run` | [Hosted pass and six-kernel log](https://github.com/rois1995/CFD_Lean/actions/runs/49025754499/job/150799257630) | `09d1867c3e62c12b3f4fb5180f9ae33b886aa4745a640eebd065a0abc9d9b908` |
| `FP3-capture` | [Hosted pass and six-kernel log](https://github.com/rois1995/CFD_Lean/actions/runs/49025754499/job/150799257632) | `a9388d0620c3fd5ff6eea813f11177c5dacb1f771cfe0647e9d0103f7a8dfefc` |

The [native build artifact](https://github.com/rois1995/CFD_Lean/actions/runs/49025754499/artifacts/16638729292) records the clean `fv1d` build, compiler and link arguments, toolchain,
coefficient words, width and callback evidence, and whole-executable fused-arithmetic scan. The archived and
active Forward Euler callback had byte-identical elaborated types and axiom lists. Independently computed rational
controls replay both isolated blend overflow guards, the half-subnormal term, coefficient correction, and the
next binary64 value over the timestep cap. The [verified replay report](../../evidence/CONTRACTS/fp3-native-production-0e72aed1.json) records the checked
provenance and the temporary qualification used for that exact executable.

The formal statements and the trusted compiled callback boundary follow the [contract freeze](FP3-RUN-Contract-Freeze.md)
and [capture crosswalk](FP3-Run-Capture.md). The distribution authority authenticates the reviewed per-executable
record and installs it alongside the matching binary. This development acceptance approves the tested build and
its replay. A distribution still requires its own authenticated installation.

The [integration build artifact](https://github.com/rois1995/CFD_Lean/actions/runs/49025754481/artifacts/16639298443) SHA-256 `7ebf61af4197f614bbb4dcd1be108c87f0634e8dd9d7de0fb96964cb6167c979` confirms the exact reviewed
source tree, the dependency closure, the nine independent rational C4 comparisons, and the multi-block demo
with its two certified prefixes and two later-stage CFL refusals. The external review included the completed hosted integration evidence.

The [C3 closure audit](C3-Closure-Audit.md) records the finite-volume retirement and the composition coverage.
The [C4 acceptance](C4-Acceptance.md) records the exact-real scalar periodic Forward Euler result.
