# C3 · Bind the native observation to the shared Burgers tableau

For first-order uniform Burgers, the dyadic and shadow evidence bind the saved output to the same forward Euler operator and SSPRK3 tableau used by the compiled driver. The proof compares each pure native stage on the preserved cell count and uses the existing equality for the blend arithmetic. The first-order observation proof uses the shared operator directly. The shadow record proof already uses this observation binding and inherits the same dependency change. The public legacy equality remains available until the historical registry has an archived binding.

## Principles compliance

This change applies principles 2, 9–12 and 18 of the [repository principles](../roadmap/PRINCIPLES.md). The driver expressions that run at runtime are unchanged. The source projection in the historical verifier identifies the exact proof-only driver revision. The closure fixture checks both the dyadic observation and the reconstructed shadow record against the retired array steps and the old Burgers model. The CI also runs the existing compiled certificate and native replay controls.
