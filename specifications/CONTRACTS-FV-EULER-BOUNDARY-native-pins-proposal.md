# F8 native source transition

The F8 proposal freeze is `9aaa1ddb9009b46f4528841e75b49036b5154eb4`.
This separate transition preserves archived qualification checks when the
three reviewed source files advance from develop `75d3cce5d4cebe28548b59f3af66fbb49c5c4daf`.
It covers only the exact byte changes in the preview with SHA-256
`f72aed6a3c93f739dd007530447f622b8158b9f07b16e0182a7436d724bf8595`.

| Path | Predecessor SHA-256 | Successor SHA-256 |
| --- | --- | --- |
| `FVMain.lean` | `d4494b1c25fc36a3cc163a56949d461321218a825f89d0acb42ba5eb63fdd00d` | `12ef183f8cb92789b35790dac9c55f7f11255a6354ad7dfc2f83890606acacc7` |
| `FV2Main.lean` | `98686391e34358d0ecdd865ef8cbccefea7c44211892520b5aa7746a7af71184` | `d6c26f750f8f541586e1eac45fb63dbab897cc402215b445132974ce149ed754` |
| `CaseFile/Indexed.lean` | `a2dd356fdcfeb8c28823b8fa3bd58f5ac8217e34ce475e6142476c0d0f16617f` | `cfbb11b2a3c33ed7c4010c189239c8205a2a30f12696681964dcb8dbbf3270dd` |

## Principles compliance

This transition follows [Principles 1–3 and 6](../roadmap/PRINCIPLES.md)
and [Sequencing §6, Boundary-condition framework](../roadmap/SEQUENCING.md#6-boundary-condition-framework).
Its scope is driver dispatch and parser reuse. The generic reconstruction,
lift, transfer, scatter, limiter and time layers retain their existing code.

The two driver successors import the physical boundary entry point,
route the dedicated F8 verification and face-control flags, and select
the physical route from the raw case header before F7 and legacy dispatch.
They forward the case bytes and the existing output options to the
new path. Conflicting legacy options refuse explicitly. Nonphysical
cases continue through their existing branches. The 1D physical hook
rejects all four budget fields carried by the existing output parser,
including the euler-interval budget. Validate ordinary output and
paired incompatible legacy budget invocations on the installed driver.

The indexed reader exposes its reusable array, point, record and Euler
primitive readers. The record reader may admit a boundary sample centre
key when called from the physical parser. Its default retains the
exact old accepted fields. The physical parser independently requires
the key for each external face and checks the decoded sample point.

Before historical checks, verify the independently frozen transition
and record, the committed source successor's ancestry, each exact live
successor Git blob and SHA-256, and the archived predecessor blob and
SHA-256. Only when all match supply the exact predecessor bytes from
B to the historical F7, F6, MD64 and earlier source-pin checks. Enforce
the new live pins independently. Keep the prior statement, arithmetic,
source-qualification and release evidence identities.
