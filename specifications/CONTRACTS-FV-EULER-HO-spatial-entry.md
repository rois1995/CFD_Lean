# F9 spatial profile native entry binding

The reviewed base is `8a24f00eabb2c0bc5ba03c3890432e5f7814d44c` with
tree `ec51a5c4eac569eaca9bb968a761ecbbcd5cc2d3`. The resource profile
contract has SHA-256 `224bf7234b6da7cfd652e65ba4120d969691a2d70a8cf33daa4a67fa3a0c6710`.

The exact `FV2Main.lean` change inserts two lines at the start of
`main`.

```lean
  if args.contains "--f9-spatial" then
    return ← F9Driver.spatialCommand args
```

With headers `--- a/FV2Main.lean` and `+++ b/FV2Main.lean` and no
Git metadata the LF-terminated patch has SHA-256
`ca1df56d765b50c360b6fdd32bd9e1301f2fb8b0721640cd3a82c9344194d9bc`.
The predecessor blob is `c912dcbc3f94ede2782b530d02b6805637014b0f`
with SHA-256 `82c55fe4b600e030dafc9359ba002eb9249397d006175ef712ddfad95f85922b`.
The successor blob is `354956b12dbb8984cbaaf9ad0bd8589e5dfcff56`
with SHA-256 `e4442f42c3f2f562d7a79eb0f82826d074cb6be10c374cfa290734901cd1c7d7`.
The binding checks the patch placement, the exact source identities,
the reviewed ancestry, the preserved imports and the earlier driver
projection. The original source pin and the other entry point remain
bound to their historical sources.

The installed positive controls compare complete execution payloads
after excluding case identity and independently replay both kinds.
The refusal controls include the frozen resource limits, mixed flags,
missing output, wrong argument order, extra trailing arguments and
missing or mismatched report kinds.
