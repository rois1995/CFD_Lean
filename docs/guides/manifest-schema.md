# Extend a run manifest schema

A saved run has an outer `run.json` format and independently versioned
payloads. Pick the version that owns the change before editing a driver.

| Version | Producer | Compatibility rule |
| --- | --- | --- |
| `run.json.format_version` | [`RunOutput.Writer.finish`](../../RunOutput.lean) in 1D and the [2D manifest writer](../../FV2Main.lean) | Existing readers of format 1 still need the same required members and CSV meanings. Add optional metadata when existing readers can continue to interpret the run. For incompatible changes, define a new format version and an explicit reader migration. |
| `case.schema_version` | The resolved case metadata from [`fv1d`](../../FVMain.lean) or [`fv2d`](../../FV2Main.lean) | This is the input schema version. The case object retains the JSON file's bytes digest, parsed content and effective overrides. Evolve input selection through the [case-file schema](case-files.md). |
| Nested `schema_version` for machine evidence | [`RunOutput.Writer.finish`](../../RunOutput.lean) wraps E1 and E1S using status and evidence from [`fv1d`](../../FVMain.lean). Other certificates use their own serializers, such as the [FP manifest implementation](../../fp/CFDLeanFP/BurgersFE/Manifest.lean). | The payload's checker and provenance define its schema. Update the verifier alongside changes to the required fields, encoding or trust semantics. |

## Add a field at its owner

1. Define the field's type, units, eligible path, and when it is omitted or
   null. Put shared fields in the saved-run format and selected-path
   metadata in that path's driver metadata. Use the common snapshot and
   diagnostics writers.
2. Emit provenance from the actual executed case and selected block.
   Preserve the binding between stage diagnostics and the stage consumed
   by the update. If the run stops, keep `run.json` as a completion marker
   that is written only on successful completion.
3. List conditional mathematical results in `exact_real_refinement`.
   Put a machine certificate in its versioned evidence payload only when
   the backend checker ran on an eligible path. Use the contract's
   documented status for unavailable or rejected qualification.
4. Update the relevant reader, starting with [`tools/run_data.py`](../../tools/run_data.py)
   for saved output and the documented [manifest replay](../../benchmarks/ReviewCases/contracts_manifest_replay.py)
   for contract evidence. Add a control for a valid new manifest, a legacy
   manifest without the optional field and an invalid version or payload.
   Exercise both driver entry points when they share the field.
5. Update [the saved-run guide](run-output.md), the result map and evidence
   if a new claim is exposed, and the capability registry if the supported
   scope changes. Check that the input schema, solver output and optional
   certificate can be understood independently.

For a new case-file option, decode it in the appropriate [case-file module](../../CaseFile/).
Keep existing defaults for files that omit an optional selection. Test
valid and unsupported combinations before allocating the output directory.
