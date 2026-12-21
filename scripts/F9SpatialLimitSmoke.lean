import CFDLean.Exec.FV.Contracts.EulerHO.Driver

open CFDLean.Exec.FV.Contracts.EulerHO

#guard StageProfile.stage.diskLimit == 67108865
#guard StageProfile.spatial.diskLimit == 402653184
#guard F9Driver.captureFits 32 31
#guard !(F9Driver.captureFits 32 32)
