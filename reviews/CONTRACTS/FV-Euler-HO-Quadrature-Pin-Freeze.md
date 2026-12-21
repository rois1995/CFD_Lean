# F9 ordered quadrature fold source freeze

Claude Opus 5.5, effort medium, plan mode, returned FREEZE on the exact
scope and preview on 2026-12-21. The wrapper exited zero.
The independent session was `c21443d1-f29b-46e6-9c6f-801715147573`.
The private verdict SHA-256 is
`30481ea48634a2e3ac495c0706027376b2e56ffb12f89c138f7653cd8f3c47a1`.

- Scientific proposal: `f271122ae9506fe69ee49ac2a81943f84a1570d7`
- Transverse source predecessor: `27116a1733562b2084a408cce45a64c096ef121b`
- Predecessor verification: run `50714832315` on `6787cd1392ac46ddd2a83174a24c6ada61eece13`
- Scope commit: `aa0ab99bc177d31b051eeffeb4d472264fa4c350`
- Scope SHA-256: `13c4150d9b85ad3910d28628389ef326ec925788bc6c09d31707577b74d80f37`
- Preview SHA-256: `9b7f7b664a26d4cc43eff6ba1a67d3a6a2d91b395c3792e232997018da7057da`
- Successor commit: `1264eff20cfae0919502bf9c75766583675e6b49`
- Successor Git blob: `f65bf51bea2ae32bbc238915be078d4b81a29f49`

Runtime consumers are `CartesianWeno.integratedTransfers`, the existing
`FV2Main` Cartesian path, and the explicit F9 three-point quadrature
adapter. Point rules keep the direct result. Proof consumers are
`ExecutedTransfers`, `CartesianWenoBalance`, `WenoFaces`,
`Blocks.HO.DriverRefinement`, the BLK-HO challenge, and the MD64 Burgers
and Euler Cartesian spatial paths through `WenoFaces`.

The fixture compares the actual active fold with the archived integral
body at generic, real and Float types, and tests the one-point signed
zero. The source verifier checks the active bytes, blob, ancestry and
imports before projecting to the transverse predecessor. The numerical
execution and coverage of the new F9 stage remain in cumulative review.
