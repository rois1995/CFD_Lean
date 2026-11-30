# Independent implementation acceptance of scalar upwind advection

The external reviewer approved SA-F, SA-K and SA-C at `5470efca41adb07fa3e6d70e5b6b69d0ee5501c3`,
based on `develop` at `e53022162a38ec3c482c307f96c66339b354d161`. The reviewer requested no mandatory changes.
[PR #77](https://github.com/rois1995/CFD_Lean/pull/77) merged at `e491d7b3c9f0024589d903171d6812d0194c8ba5`.

The reviewer confirmed the eight bindings in the [proof map](../../references/MD-scalar-advection.md). The production
adapter uses integrated upwind transport and separately proves consistency, reversal and zero-speed behavior. Its
constant-state and amount results specialize the accepted MD theorems. The reviewed triangles and four-cell patch
exercise the same production face functions, with respective outward rates `21` and `18` and updated amounts `75/8`
and `31/4`. The prior 621 theorem type pins and all eight new pins passed [Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/46149896588).
