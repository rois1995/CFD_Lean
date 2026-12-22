import CFDLean.Exec.FV.Contracts.EulerHO.NativeWeakBudget

open CFDLean.Exec
open CFDLean.Exec.FV
open CFDLean.Exec.FV.Contracts.EulerHO

private def mean : CartesianEuler.State Float := #v[1, 0, 0, 2]

private def range : CoordinateRange := ⟨#v[1, 0, 0, 7/4], #v[1, 0, 0, 9/4]⟩

private def budget (q : Rat) : EntropyCeiling :=
  ⟨fun p => ⟨E1.Interval.round p q q⟩⟩

private def dispatch (q : Rat) :=
  selectRadial (3/2) mean #[1/2, 1/2] range (budget q) #[⟨#v[1, 0, 0, 1.5], none, #v[1, 0, 0, 2.5]⟩]

#guard ((dispatch (1/100)).toOption.map (·.1.value)) == some (1/2)
#guard ((dispatch (1/100)).toOption.map (·.2.size)) == some 25
#guard (match dispatch (-1/100) with
  | .error problem => problem.reason == "entropy-budget-exceeded"
  | .ok _ => false)

-- Decoded final mean and fixed weak budget of the frozen pressure-outlet witness.
private def outletTrial (changed : Bool) :=
  let u : CartesianEuler.State Float := #v[1, if changed then 127/512 else 1/4, 0, 65/32]
  let values : _root_.Vector Rat 4 := #v[1, if changed then 127/512 else 1/4, 0, 65/32]
  let hull : CoordinateRange := ⟨values, values⟩
  let fixed := if changed then -1/4096 else 0
  selectRadial (3/2) u #[1/2, 1/2] hull (budget fixed) #[⟨u, none, u⟩]

#guard (match outletTrial true with
  | .error problem => problem.reason == "entropy-budget-exceeded"
  | .ok _ => false)
#guard ((outletTrial false).toOption.map (·.1.value)) == some 1

private def uneven : CoordinateStencil :=
  ⟨some (3/2, #v[1, 0, 0, 5/4]), some (5/2, #v[1, 0, 0, 13/4]), 2⟩

#guard (uneven.padding #v[1, 0, 0, 2]).toArray == #[0, 0, 0, 0]
#guard (match CoordinateRange.fromStencils (3/2) #v[1, 0, 0, 2] #[uneven] with
  | .error _ => false
  | .ok r => r.contains #v[1, 0, 0, 13/4] && !r.contains #v[1, 0, 0, 2/3])

#guard (match selectRadialWith (3/2) mean #[1/2, 1/2] range none
  #[⟨#v[(0 : Float) / 0, 0, 0, 2], none, mean⟩] with
  | .error problem => problem.reason == "nonfinite-epo-raw-sample"
  | .ok _ => false)

-- The raw scale admits the momentum residual. The selected half step
-- reduces the scale by more than half, so its scaled moment must refuse.
private def edgeMean : CartesianEuler.State Float := #v[1, 1, 0, 16777216]
private def highMomentum : Rat := 2003 + 4003 / 2^40
private def edgeState (momentum : Rat) : CartesianEuler.State Float :=
  #v[1, CFDLean.Exec.FV.Contracts.EulerBoundary.physicalFloat momentum, 0, 16777216]
private def edgeRange : CoordinateRange :=
  ⟨#v[1, -1000, 0, 16777216], #v[1, (1 + highMomentum)/2, 0, 16777216]⟩
private def edgeGroups : Array (HighOrderNative.Samples (CartesianEuler.State Float)) :=
  #[⟨edgeState (-1000), some (edgeState (-1000)), edgeState highMomentum⟩]
private def edgeWeights : Array Rat := #[1/3, 1/3, 1/3]

#guard ((ReconstructionBudgetInput.ofGroups #v[1, 1, 0, 16777216] edgeWeights edgeGroups).toOption.any
  (·.withinMomentBound))
#guard (match selectRadialWith (3/2) edgeMean edgeWeights edgeRange none edgeGroups with
  | .error problem => problem.reason == "reconstruction-moment-mismatch"
  | .ok _ => false)

private def plateau : CartesianEuler.State Float := #v[1, 0, 0, 3/2]
private def exactPlateau : CartesianEuler.State Rat := #v[1, 0, 0, 3/2]
private def plateauRange : CoordinateRange := ⟨#v[1, 0, 0, 1], #v[1, 0, 0, 2]⟩
private def plateauBudget (identity : CartesianEuler.State Rat) : InheritedEntropyBudget :=
  ⟨⟨fun p => stateEntropy p (epoLogTerms p) (3/2) exactPlateau⟩, some identity⟩
private def plateauTrial (identity : CartesianEuler.State Rat) (weights : Array Rat) :=
  selectRadialWith (3/2) plateau weights plateauRange (some (plateauBudget identity))
    #[⟨plateau, none, plateau⟩]

#guard ((plateauTrial exactPlateau #[1/2,1/2]).toOption.any fun (chosen, _) =>
  chosen.value == 1 && chosen.receipt.exactIdentity)
#guard (match plateauTrial #v[1, 0, 0, 2] #[1/2,1/2] with
  | .error problem => problem.reason == "interval-inconclusive-entropy-budget"
  | .ok _ => false)
#guard (match plateauTrial exactPlateau #[1/4,1/4] with
  | .error problem => problem.reason == "invalid-entropy-sample-weights"
  | .ok _ => false)
#guard ((selectRadialWith (3/2) plateau #[1/2,1/2] plateauRange
  (some (plateauBudget exactPlateau)) #[⟨#v[1, 0, 0, 1], none, #v[1, 0, 0, 2]⟩]).toOption.any
  fun (_, trials) => trials.any (fun trial => trial.failure.isSome))
