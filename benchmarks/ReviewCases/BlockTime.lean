import CFDLean.Exec.FV.Tableau

namespace CFDLean.ReviewCases.BlockTime

open CFDLean.Exec.FV

private abbrev negativeBlend : ShuOsherTableau Rat where
  count := 2
  instruction label := Fin.cases (.fe 0 0)
    (Fin.cases (.blend (-1/4) 0 (5/4) 1) (fun i => Fin.elim0 i)) label
  output := 2

private def step : FEAction Id (Fin negativeBlend.count) Unit Rat := fun _ _ _ _ => 0

private def mix : BlendAction Id (Fin negativeBlend.count) Rat Rat :=
  fun _ a x b y => a * x + b * y

-- Control (c) uses the production interpreter. Its only Forward Euler result
-- is in [0,1], while the negative blend puts the output outside that interval.
#guard Id.run (step 0 () () 1) == (0 : Rat)
#guard Id.run (runTableau negativeBlend (fun _ _ _ => ()) step mix () () 1) == (-1/4 : Rat)

end CFDLean.ReviewCases.BlockTime
