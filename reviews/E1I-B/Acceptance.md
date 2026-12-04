# Independent E1I-B implementation acceptance

The independent reviewer accepted E1I-B-1 through E1I-B-4 in [PR #134](https://github.com/rois1995/CFD_Lean/pull/134) at `ea3af6aeb1d82021649276f7d2e53d26e4b1dbed`.

| Review input | Revision |
| --- | --- |
| Reviewed implementation | `ea3af6aeb1d82021649276f7d2e53d26e4b1dbed` |
| Develop base | `22bf0fcf6d8d3c1a9e32c4def1022f898cccc68f` |
| Frozen proposal and oracle | `6a624a64c19bc6834c6426ead27ae59a2c4d20b0` |
| Kernel snapshot | `e15de8b9f8281032fd24206ff04305270f847b8e` |

## Accepted bindings

All theorem names below have the namespace `CFDLean.Exec.E1.Interval`.

- **E1I-B-1**. `round_encloses`, `singleton_encloses`, `singleton_endpoints`, `add_encloses`, `sub_encloses`, `neg_encloses`, `mul_encloses`, `div_encloses`, `divisor_ne_zero`, `absolute_encloses`, `maximum_encloses`, `compareLE_sound`, `compareLT_sound`, `positive_sound`, `scalar_min_encloses`, `maxmodSame_encloses`
- **E1I-B-2**. `euler_encloses`, `ssprk3_encloses`
- **E1I-B-3**. `check_sound`, `checkBurgers_sound`
- **E1I-B-4**. Compiled and independent replay controls.

The checker binds observed words to the pinned uniform periodic Burgers Forward Euler and SSPRK3 steps and bounds
every accepted cell against the exact-real discrete trajectory at decoded inputs. The E0 array refinements
identify the real kernel steps with the discrete scheme. Native interpretation assumes faithful compiled execution,
agreement with Float.Model, faithful word recovery and accurate build provenance.

[Contract freeze](Contract_Freeze.md) · [Proof map](../../references/E1I-B.md) · [Result map](../../specifications/E1I-B-results.json)

The accepted artifact adds 20 theorem types and preserves all 777 inherited types.
Its raw-type SHA-256 is `fbbcd476dff92d9bec5023956f00c96281f5601051bbafd9df350f0e4f13dd98`.

## Hosted native replay

The compiled `e1IntervalReplay --measure` ran at checkout `da43e160d3c1f512f7431ebcb9b202ef945fe738`.
`uname -sm` reported `Linux x86_64`. The toolchain was
`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`.
The executable SHA-256 was `5bd50870211a3d62909d0888c21fc54caa6be8f657efdd0cddd0f510e4a36b0d`.
All 12 traces accepted. Checker time includes binding the words of the already observed trace.
[Hosted replay](https://github.com/rois1995/CFD_Lean/actions/runs/47166528729)

| Method | Cells | Steps | Precision | First width | Maximum width | Maximum cell bound | Checker time (ns) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| FE | 64 | 8 | 64 | 0 | 31/18446744073709551616 | 2829/18446744073709551616 | 96722329 |
| FE | 64 | 8 | 80 | 0 | 29/1208925819614629174706176 | 11562479/75557863725914323419136 | 93181364 |
| SSPRK3 | 64 | 8 | 64 | 5/18446744073709551616 | 189/9223372036854775808 | 12093/18446744073709551616 | 328383827 |
| SSPRK3 | 64 | 8 | 80 | 5/1208925819614629174706176 | 365/1208925819614629174706176 | 787584521/1208925819614629174706176 | 302742969 |
| FE | 512 | 16 | 64 | 0 | 301/9223372036854775808 | 2465/9223372036854775808 | 1672571689 |
| FE | 512 | 16 | 80 | 0 | 139/302231454903657293676544 | 318703231/1208925819614629174706176 | 1612523592 |
| SSPRK3 | 512 | 16 | 64 | 5/18446744073709551616 | 11587/18446744073709551616 | 27723/18446744073709551616 | 5639188979 |
| SSPRK3 | 512 | 16 | 80 | 5/1208925819614629174706176 | 2957/302231454903657293676544 | 739522827/604462909807314587353088 | 5073481110 |
| FE | 4096 | 8 | 64 | 0 | 1/576460752303423488 | 803/4611686018427387904 | 6518882998 |
| FE | 4096 | 8 | 80 | 0 | 31/1208925819614629174706176 | 104824545/604462909807314587353088 | 6375791171 |
| SSPRK3 | 4096 | 8 | 64 | 5/18446744073709551616 | 385/18446744073709551616 | 12093/18446744073709551616 | 22373351952 |
| SSPRK3 | 4096 | 8 | 80 | 5/1208925819614629174706176 | 193/604462909807314587353088 | 787584521/1208925819614629174706176 | 20883375958 |

At 80 bits the three-step plateau maximum widths were `6·2^-80` for FE and `22·2^-80` for SSPRK3.
The short fixture comparison below is empirical for the same observed runs. The intervals and E1P/E1S
give separate bounds on those fixtures.

| Method | Prefix | Interval per-cell | Interval weighted L¹ | E1P/E1S per-cell | E1P/E1S weighted L¹ |
| --- | ---: | ---: | ---: | ---: | ---: |
| FE | 1 | 44739243/604462909807314587353088 | 469762053/1208925819614629174706176 | 3/4503599627370496 | 9/4503599627370496 |
| FE | 2 | 59652325/1208925819614629174706176 | 335544333/1208925819614629174706176 | 3/2251799813685248 | 9/2251799813685248 |
| FE | 3 | 154654175/1208925819614629174706176 | 805306395/1208925819614629174706176 | 9/4503599627370496 | 27/4503599627370496 |
| SSPRK3 | 1 | 68857931/604462909807314587353088 | 88080387/151115727451828646838272 | 19/9007199254740992 | 57/9007199254740992 |
| SSPRK3 | 2 | 443839249/1208925819614629174706176 | 2013265977/1208925819614629174706176 | 19/4503599627370496 | 57/4503599627370496 |
