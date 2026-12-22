import CFDLean.Exec.FV.Contracts.EulerHO.Driver

open CFDLean.Exec.FV.Contracts.EulerHO
open Lean

#guard StageProfile.stage.diskLimit == 67108865
#guard StageProfile.spatial.diskLimit == 402653184
#guard StageProfile.compact.diskLimit == StageProfile.stage.diskLimit
#guard StageProfile.compact.indexedLimit == StageProfile.stage.indexedLimit
#guard F9Driver.captureFits 32 31
#guard !(F9Driver.captureFits 32 32)

#guard F9Driver.expansionIndex "0" == some 0
#guard F9Driver.expansionIndex "120" == some 120
#guard ["", "01", "1_0", "+1", "-1", "١"].all fun s => (F9Driver.expansionIndex s).isNone

private def forward : Json :=
  Json.mkObj [("kind", toJson "forward"), ("label", toJson (0 : Nat)),
    ("input_words", toJson "old"), ("output_words", toJson "new"),
    ("time_word", toJson "0"), ("cell_rate_words", .arr #[]),
    ("mean_entropy_ledger", .null), ("interior", .arr #[]), ("boundary", .arr #[]),
    ("sample_observations", toJson (String.ofList (List.replicate 512 'x')))]

#guard match compactVisits (toJson "old") (toJson "new") #[forward] with
  | .error _ => false
  | .ok visits =>
    let bytes := (Json.arr visits).compress.utf8ByteSize
    withinStageLimit (bytes+1) bytes && F9Driver.captureFits (bytes+1) bytes &&
      !(withinStageLimit bytes bytes) && !(F9Driver.captureFits bytes bytes) &&
      !(withinStageLimit (bytes+1) (Json.arr #[forward]).compress.utf8ByteSize)

#guard (compactVisits (toJson "wrong") (toJson "new") #[forward]).isOk == false

#guard expandedBatchLimit == 402653184
#guard F9Driver.captureFits CFDLean.Exec.FV.Contracts.EulerBoundary.reportCap 67108863
#guard !(F9Driver.captureFits CFDLean.Exec.FV.Contracts.EulerBoundary.reportCap 67108864)
#guard F9Driver.captureFits expandedBatchLimit 402653183
#guard !(F9Driver.captureFits expandedBatchLimit 402653184)

#guard
  let step := Json.mkObj [("step", toJson (0 : Nat))]
  let bytes := step.compress.utf8ByteSize
  let used := expandedBatchLimit - bytes - 1
  let envelope := Json.mkObj [("steps", .arr #[step])]
  let overhead := envelope.compress.utf8ByteSize - bytes
  (collectExpandedStep used (some #[]) step).2 == some #[step] &&
    (collectExpandedStep (used+1) (some #[]) step).2.isNone &&
    !(F9Driver.captureFits expandedBatchLimit (used+bytes+overhead))
