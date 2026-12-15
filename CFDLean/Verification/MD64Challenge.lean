import CFDLean.Verification.FVMultidimensionalBurgers
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerLineRecord
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerLineEntropy
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianRecord
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianMeshEntropy
import CFDLean.Exec.FV.Contracts.Entropy.CartesianMusclRows
import CFDLean.Exec.FV.Contracts.Entropy.CartesianWenoBalance

/-! Statement surfaces for the frozen multidimensional trajectory and exact entropy claims. -/

namespace CFDLean.Verification.MD64Challenge

open CFDLean CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.FV.Contracts
open CFDLean.Exec.FV.Contracts.Multidimensional CFDLean.Exec.FV.Contracts.Entropy.Cartesian
open CFDLean.Scalar.FiniteVolume.ClosedMesh CFDLean.Exec.E1.Interval
open CFDLean.PeriodicMesh2D (Cell Face cellIndex faceIndex neighbor)
open Mesh2D (Values Area)
open Mesh2D.Euler (State physical)
open CFDLean.Exec.FV.Contracts.Blocks (euler2DDomain)
open Real (log)
open CFDLean.Exec.FV1D (EulerState pressure)
open scoped BigOperators

set_option linter.unusedVariables false

private noncomputable def rowTransfer {n : Nat} (epsilon : {a : ℝ // 0 < a}) (u : Fin n → ℝ) (col : Fin n) : ℝ :=
  Burgers.Rusanov.eval (rowNormal epsilon u prevIdx nextIdx col)
    (rowNormal epsilon u nextIdx prevIdx (finRotate n col))

/-- MD64-B -/
noncomputable def CartesianQuadraticChange : Prop :=
  ∀ {C F B : Type} [Fintype C] [Fintype F] [Fintype B] [IsEmpty B] [DecidableEq C] (m : Assembly.Interfaces C F B) (volume : C → ℝ) (dt : ℝ)
    (u : C → ℝ) (transfer : F → ℝ) (positive : ∀ c, 0 < volume c),
    entropy volume (candidate m volume dt u transfer) - entropy volume u =
      -dt * production m u transfer + dt^2 * squaredDivergence m volume transfer / 2

/-- MD64-B -/
noncomputable def CartesianBurgersSsprk : Prop :=
  ∀ {n : Nat} (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon dt : ℝ)
    (u : Values ℝ (n * n)) {out : _root_.Vector (Values ℝ (n * n)) 6}
    (accepted : checkedSSPRK3 h method epsilon dt u = .ok out) (i : Fin 6),
    entropy (geometry h).volume out[i].get ≤ entropy (geometry h).volume u.get ∧ (∑ c, (geometry h).volume c * out[i][c]) = ∑ c, (geometry h).volume c * u[c]

/-- MD64-B -/
noncomputable def BurgersMusclRowReduction : Prop :=
  ∀ {n : Nat} (h : 2 ≤ n) (muscl : Bool) (u : Fin n → ℝ) (dt : ℝ)
    (row col : Fin n),
    (CartesianBurgers.forward (grid h) (topology n) (Mesh2D.PeriodicMUSCL.realSeam h 0)
      (if muscl then .vanLeer else .firstOrder) (fun _ => true) 0 quadrature dt (repeatRow u))[(cellIndex n (row, col)).val] =
      u col - (dt / ((1 : ℝ) / n)) *
        (rowFirstOrMusclTransfer muscl u col - rowFirstOrMusclTransfer muscl u ((finRotate n).symm col))

/-- MD64-B -/
noncomputable def BurgersWenoRowReduction : Prop :=
  ∀ {n : Nat} (h : 2 ≤ n) (epsilon : {a : ℝ // 0 < a}) (u : Fin n → ℝ)
    (dt : ℝ) (row col : Fin n),
    (CartesianBurgers.forward (grid h) (topology n) (Mesh2D.PeriodicMUSCL.realSeam h 0)
      .weno (fun _ => true) epsilon.val quadrature dt (repeatRow u))[(cellIndex n (row, col)).val] =
      u col - (dt / ((1 : ℝ) / n)) *
        (rowTransfer epsilon u col - rowTransfer epsilon u ((finRotate n).symm col))

/-- MD64-B -/
noncomputable def BurgersNativePrefixes : Prop :=
  ∀ {p n : Nat} (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon : ℚ)
    {u : Values (Eval p) (n * n)} {v : Values ℝ (n * n)} (states : RelatedValues Eval.Fits u v)
    {observations : List ObservedStep} {out : BurgersPrefixes p n}
    (accepted : certifyBurgersPrefixes p h method epsilon u observations = .ok out),
    List.Forall₂ (fun observed report => E1.value observed.timestep = some report.1 ∧ 0 < report.1)
      observations out.reports ∧
    RelatedValues Eval.Fits out.enclosure (burgersPrefix h method epsilon v (out.reports.map Prod.fst)) ∧
    burgersPrefixSlots h method epsilon v observations out.reports

/-- MD64-E1 -/
noncomputable def EulerLineUsedTraces : Prop :=
  ∀ {p : Nat} (method : EulerLineMethod)
    {dx gamma epsilon dt : Eval p} {width g regularization step : ℝ}
    (hdx : dx.Fits width) (hg : gamma.Fits g) (he : epsilon.Fits regularization) (ht : dt.Fits step)
    {u : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)} (held : ArrayRel EulerFits u v)
    {out : Array (EulerState (Eval p))}
    (accepted : intervalEulerLineForward method dx gamma epsilon dt u = .ok out),
    let used := eulerLineSelect (realEulerValid g) v (eulerLineRawPairs method width regularization v)
    ArrayRel EulerFits out (realEulerLineForward method width g regularization step v) ∧
    ∀ i : Fin v.size,
      HasEulerMargins g v[i] ∧ HasEulerMargins g (used.get i).1 ∧ HasEulerMargins g (used.get i).2 ∧
      step * eulerLineRate width g Real.sqrt used i ≤ 1 / 2

/-- MD64-E1 -/
noncomputable def EulerLineNativeSlots : Prop :=
  ∀ {p : Nat} (method : EulerLineMethod) (dx gamma epsilon : ℚ)
    {u : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)} (held : ArrayRel EulerFits u v)
    {obs : ObservedStep} {out : TrajectoryStep (Array (EulerState (Eval p)))}
    (accepted : certifyEulerLineStep p method dx gamma epsilon u obs = .ok out),
    let exact := exactEulerLineSlots method dx gamma epsilon out.dt v
    E1.value obs.timestep = some out.dt ∧ 0 < out.dt ∧
    ArrayRel EulerFits out.enclosure exact[5] ∧
    ∀ i : Fin 6, ∃ bound, out.reports[i.val]? = some bound ∧
      SlotSound dx obs.slots[i] (packEuler exact[i]) bound ∧
      ∀ j (hj : j < exact[i].size), HasEulerMargins (gamma : ℝ) exact[i][j]

/-- MD64-E1 -/
noncomputable def EulerLineNativePrefixes : Prop :=
  ∀ {p : Nat} (method : EulerLineMethod) (dx gamma epsilon : ℚ)
    {u : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)} (held : ArrayRel EulerFits u v)
    {observations : List ObservedStep} {out : TrajectoryReport (Array (EulerState (Eval p)))}
    (accepted : certifyTrajectory (certifyEulerLineStep p method dx gamma epsilon) u observations = .ok out),
    List.Forall₂ (fun observed report => E1.value observed.timestep = some report.1 ∧ 0 < report.1)
      observations out.reports ∧
    ArrayRel EulerFits out.enclosure
      (exactTrajectory (exactEulerLineSlots method dx gamma epsilon) v (out.reports.map Prod.fst)) ∧
    trajectorySlots dx (exactEulerLineSlots method dx gamma epsilon) packEuler v observations out.reports

/-- MD64-E2 -/
noncomputable def EulerCartesianUsedTraces : Prop :=
  ∀ {p n : Nat} (h : 2 ≤ n) (method : CartesianEuler.Method)
    {gamma epsilon dt : Eval p} {g e step : ℝ} (hg : gamma.Fits g) (he : epsilon.Fits e) (ht : dt.Fits step)
    {u : Values (CartesianEuler.State (Eval p)) (n * n)} {v : Values (CartesianEuler.State ℝ) (n * n)} (held : RelatedValues EulerCartesianFits u v)
    {out : Values (CartesianEuler.State (Eval p)) (n * n)} {expectedBranch : Option Lean.Json}
    (success : intervalEulerCartesianForward h method gamma epsilon dt u expectedBranch = .ok out),
    RelatedValues EulerCartesianFits out (realEulerCartesianForward h method g e step v) ∧
    (∀ i, HasEulerCartesianMargins g (v.get i) ∧ step * (realEulerCartesianRates h method g e v).get i ≤ 1 / 2) ∧
    ∀ f k, let points := (realEulerCartesianPoints h method g e v).get f
      HasEulerCartesianMargins g (points.1.get k) ∧ HasEulerCartesianMargins g (points.2.get k)

/-- MD64-E2 -/
noncomputable def EulerCartesianNativeSlots : Prop :=
  ∀ {p n : Nat} (h : 2 ≤ n) (method : CartesianEuler.Method) (gamma epsilon : ℚ)
    {u : Values (CartesianEuler.State (Eval p)) (n * n)} {v : Values (CartesianEuler.State ℝ) (n * n)} (held : RelatedValues EulerCartesianFits u v)
    {obs : ObservedStep} {out : TrajectoryStep (Values (CartesianEuler.State (Eval p)) (n * n))}
    (accepted : certifyEulerCartesianStep p h method gamma epsilon u obs = .ok out),
    let exact := realEulerCartesianStages h method (gamma : ℝ) (epsilon : ℝ) (out.dt : ℝ) v
    E1.value obs.timestep = some out.dt ∧ 0 < out.dt ∧
    RelatedValues EulerCartesianFits out.enclosure exact[5] ∧
    ∀ i : Fin 6, ∃ bound, out.reports[i.val]? = some bound ∧
      SlotSound (squareCellVolume n) obs.slots[i] (packEulerCartesian exact[i]) bound ∧
      ∀ j, HasEulerCartesianMargins (gamma : ℝ) (exact[i].get j)

/-- MD64-E2 -/
noncomputable def EulerCartesianNativePrefixes : Prop :=
  ∀ {p n : Nat} (h : 2 ≤ n) (method : CartesianEuler.Method) (gamma epsilon : ℚ)
    {u : Values (CartesianEuler.State (Eval p)) (n * n)} {v : Values (CartesianEuler.State ℝ) (n * n)} (held : RelatedValues EulerCartesianFits u v)
    {observations : List ObservedStep} {out : TrajectoryReport (Values (CartesianEuler.State (Eval p)) (n * n))}
    (accepted : certifyTrajectory (certifyEulerCartesianStep p h method gamma epsilon) u observations = .ok out),
    let step := fun (dt : ℚ) => realEulerCartesianStages h method (gamma : ℝ) (epsilon : ℝ) (dt : ℝ)
    List.Forall₂ (fun observed report => E1.value observed.timestep = some report.1 ∧ 0 < report.1)
      observations out.reports ∧
    RelatedValues EulerCartesianFits out.enclosure (exactTrajectory step v (out.reports.map Prod.fst)) ∧
    trajectorySlots (squareCellVolume n) step packEulerCartesian v observations out.reports

/-- MD64-E-ENT -/
noncomputable def PhysicalEntropyConvex : Prop :=
  ∀ {gamma : ℝ} (hg : 1 < gamma),
    ConvexOn ℝ (euler2DDomain gamma) (physicalEulerEntropy gamma)

/-- MD64-E-ENT -/
noncomputable def PhysicalLineEntropyConvex : Prop :=
  ∀ {gamma : ℝ} (hg : 1 < gamma),
    ConvexOn ℝ {u : EulerState ℝ | 0 < u 0 ∧ 0 < pressure 1 2 gamma u}
      (fun u => -(u 0) * (log (pressure 1 2 gamma u) - gamma * log (u 0)))

/-- MD64-E-ENT -/
noncomputable def PhysicalContactPositive : Prop :=
  ∀ {gamma p rate r s : ℝ} (hg : 1 < gamma) (hp : 0 < p) (hr : 0 < r) (hs : 0 < s)
    (normal v : Area ℝ) (speed : 0 < rate) (dominates : |contactNormalVelocity normal v| ≤ rate),
    RusanovFaceEntropy (Blocks.euler2DDomain gamma) (physicalEulerEntropy gamma) (Mesh2D.Euler.physical gamma normal)
      (eulerEntropyFlux gamma normal) rate (eulerContact gamma p v r) (eulerContact gamma p v s)

/-- MD64-E-ENT -/
noncomputable def PhysicalContactStrict : Prop :=
  ∀ {gamma : ℝ} (hg : 1 < gamma) (p : ℝ) (v : Area ℝ),
    StrictConvexOn ℝ (Set.Ioi 0) (fun d => physicalEulerEntropy gamma (eulerContact gamma p v d))

/-- MD64-E-ENT -/
noncomputable def LineEntropyLocal : Prop :=
  ∀ {n : Nat} {dx g dt : ℝ} (hg : 1 < g) (hx : 0 < dx) (ht : 0 ≤ dt)
    (u : EulerLineField n) (i : Fin n) (mean : u i ∈ eulerLineDomain g)
    (first : eulerLineEntropyReady g dx dt (Array.ofFn u))
    (second : eulerLineEntropyReady g dx dt (Array.ofFn (eulerLineFieldForward dx g dt u)))
    (third : eulerLineEntropyReady g dx dt
      (Array.ofFn ((3/4 : ℝ) • u + (1/4 : ℝ) • eulerLineFieldForward dx g dt (eulerLineFieldForward dx g dt u)))),
    let f : EulerLineField n → EulerLineField n := eulerLineFieldForward dx g dt
    let middle := (3/4 : ℝ) • u + (1/4 : ℝ) • f (f u)
    let divergence := fun (q : EulerLineField n) => eulerLineQ g (q i) (q (nextIdx i)) -
      eulerLineQ g (q (prevIdx i)) (q i)
    Time.SSP.ssprk3 f u i ∈ eulerLineDomain g ∧
    eulerLineEntropy g (Time.SSP.ssprk3 f u i) ≤ eulerLineEntropy g (u i) -
      (dt/dx) * ((divergence u + divergence (f u))/6 + (2/3) * divergence middle)

/-- MD64-E-ENT -/
noncomputable def LineEntropyGlobal : Prop :=
  ∀ {n : Nat} {dx g dt : ℝ} (hg : 1 < g) (hx : 0 < dx) (ht : 0 ≤ dt)
    (u : EulerLineField n) (mean : ∀ i, u i ∈ eulerLineDomain g)
    (first : eulerLineEntropyReady g dx dt (Array.ofFn u))
    (second : eulerLineEntropyReady g dx dt (Array.ofFn (eulerLineFieldForward dx g dt u)))
    (third : eulerLineEntropyReady g dx dt
      (Array.ofFn ((3/4 : ℝ) • u + (1/4 : ℝ) • eulerLineFieldForward dx g dt (eulerLineFieldForward dx g dt u)))),
    ∑ i : Fin n, dx * eulerLineEntropy g (Time.SSP.ssprk3 (eulerLineFieldForward dx g dt) u i) ≤
      ∑ i : Fin n, dx * eulerLineEntropy g (u i)

/-- MD64-E-ENT -/
noncomputable def LineEntropyConservation : Prop :=
  ∀ {n : Nat} (dx g dt : ℝ) (k : Fin 3) (u : EulerLineField n),
    ∑ i : Fin n, dx * Time.SSP.ssprk3 (eulerLineFieldForward dx g dt) u i k =
      ∑ i : Fin n, dx * u i k

/-- MD64-E-ENT -/
noncomputable def CartesianEntropyLocal : Prop :=
  ∀ {n : Nat} (h : 2 ≤ n) {g dt : ℝ} (hg : 1 < g) (ht : 0 ≤ dt)
    (u : EulerCartesianField n) (c : Cell n) (mean : u c ∈ Blocks.euler2DDomain g)
    (first : cartesianEulerEntropyReady g dt u)
    (second : cartesianEulerEntropyReady g dt (exactEulerCartesianFirstOrder h g dt u))
    (third : cartesianEulerEntropyReady g dt ((3/4 : ℝ) • u +
      (1/4 : ℝ) • exactEulerCartesianFirstOrder h g dt (exactEulerCartesianFirstOrder h g dt u))),
    let f := exactEulerCartesianFirstOrder h g dt
    let mid := (3/4 : ℝ) • u + (1/4 : ℝ) • f (f u)
    Time.SSP.ssprk3 f u c ∈ Blocks.euler2DDomain g ∧
    physicalEulerEntropy g (Time.SSP.ssprk3 f u c) ≤ physicalEulerEntropy g (u c) - (dt / (1/n : ℝ)^2) *
      ((cartesianEulerEntropyDivergence g u c + cartesianEulerEntropyDivergence g (f u) c)/6 +
        (2/3) * cartesianEulerEntropyDivergence g mid c)

/-- MD64-E-ENT -/
noncomputable def CartesianEntropyGlobal : Prop :=
  ∀ {n : Nat} (h : 2 ≤ n) {g dt : ℝ} (hg : 1 < g) (ht : 0 ≤ dt)
    (u : EulerCartesianField n) (mean : ∀ c, u c ∈ Blocks.euler2DDomain g)
    (first : cartesianEulerEntropyReady g dt u)
    (second : cartesianEulerEntropyReady g dt (exactEulerCartesianFirstOrder h g dt u))
    (third : cartesianEulerEntropyReady g dt ((3/4 : ℝ) • u +
      (1/4 : ℝ) • exactEulerCartesianFirstOrder h g dt (exactEulerCartesianFirstOrder h g dt u))),
    ∑ c : Cell n, (1/n : ℝ)^2 * physicalEulerEntropy g (Time.SSP.ssprk3 (exactEulerCartesianFirstOrder h g dt) u c) ≤
      ∑ c : Cell n, (1/n : ℝ)^2 * physicalEulerEntropy g (u c)

/-- MD64-E-ENT -/
noncomputable def CartesianEntropyConservation : Prop :=
  ∀ {n : Nat} (h : 2 ≤ n) (g dt : ℝ) (u : EulerCartesianField n) (k : Fin 4),
    ∑ c : Cell n, (1/n : ℝ)^2 * Time.SSP.ssprk3 (exactEulerCartesianFirstOrder h g dt) u c k =
      ∑ c : Cell n, (1/n : ℝ)^2 * u c k

/-- MD64-RUN -/
noncomputable def CertifiedSlotBudgets : Prop :=
  ∀ {p : Nat} {volume : ℚ} {words : Array Float} {state : Array (Eval p)}
    {exactState : Array ℝ} {out : SlotBounds}
    (positive : 0 ≤ volume) (fits : EvalArray state exactState)
    (success : certifySlot volume words state = .ok out),
    HighOrderBinary64.SoundBound volume budgets words exactState ⟨out.width, out.weightedL1⟩ ∧
    ∃ (values : Array ℚ) (size : values.size = exactState.size),
      ArrayRel (fun w q => E1.value w = some q) words values ∧
      (∀ i : Fin values.size,
        |(values[i] : ℝ) - exactState[i.val]'(size ▸ i.isLt)| ≤ (out.componentError : ℝ)) ∧
      out.componentError ≤ componentLimit

/-- MD64-RUN -/
noncomputable def CertifiedStageCfl : Prop :=
  ∀ {p : Nat} {d : Nat} {dt : Eval p} {step : ℝ} {rate : Mesh2D.Values (Eval p) d} {exactRate : Fin d → ℝ}
    (time : dt.Fits step) (encloses : ∀ i : Fin d, Eval.Fits rate[i] (exactRate i)) {out : Array ℚ}
    (checked : cflChecks dt rate = .ok out) (i : Fin d),
    step * exactRate i ≤ 1 / 2

/-- MD64-RUN -/
noncomputable def CertifiedThermodynamicChoice : Prop :=
  ∀ {p : Nat} {density : Eval p} {pressure : Unit → Eval p} {rho gasPressure : ℝ}
    (densityFit : density.Fits rho) (pressureFit : (pressure ()).Fits gasPressure)
    {selected : Bool} (success : thermodynamicBranch density pressure = .ok selected),
    selected = (decide (0 < rho) && decide (0 < gasPressure))

/-- MD64-RUN -/
noncomputable def CertifiedThermodynamicMargins : Prop :=
  ∀ {p : Nat} {density : Eval p} {pressure : Unit → Eval p} {rho gasPressure : ℝ}
    (densityFit : density.Fits rho) (pressureFit : (pressure ()).Fits gasPressure)
    (success : checkThermodynamicMargins density pressure = .ok ()),
    (eulerMargin : ℝ) ≤ rho ∧ (eulerMargin : ℝ) ≤ gasPressure

end CFDLean.Verification.MD64Challenge
