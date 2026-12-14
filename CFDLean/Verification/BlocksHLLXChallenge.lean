import CFDLean.Exec.FV.Contracts.Blocks.HLLX.DriverRefinement

/-! Executable Burgers HLL transfer, rate, driver and invariant-domain statements. -/

noncomputable section

namespace CFDLean.Verification.BlocksHLLXChallenge

open CFDLean CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.FV.Contracts.Blocks
open scoped BigOperators

abbrev TransferEq : Prop :=
  ∀ {A : Type} [AddCommGroup A] (p : A →+ ℝ),
    Instances.BurgersHLL.transfer ⇑p = burgersHLL p

abbrev RateEq : Prop :=
  ∀ {A : Type} [AddCommGroup A] (p : A →+ ℝ),
    Instances.BurgersHLL.rate ⇑p = burgersHLLRate p

abbrev LineRefines : Prop :=
  Instances.BurgersHLL.transfer Instances.BurgersHLL.line =
      burgersHLL lineBurgersProjection ∧
    Instances.BurgersHLL.rate Instances.BurgersHLL.line =
      burgersHLLRate lineBurgersProjection

abbrev DiagonalRefines : Prop :=
  Instances.BurgersHLL.transfer Instances.BurgersHLL.diagonal =
      burgersHLL diagonalBurgersProjection ∧
    Instances.BurgersHLL.rate Instances.BurgersHLL.diagonal =
      burgersHLLRate diagonalBurgersProjection

abbrev PeriodicLineMem : Prop :=
  ∀ {n : ℕ} (width : Fin n → ℝ) (area : ℝ) {lo hi : ℝ},
    (∀ (c : Fin n), 0 < width c) →
      ∀ (tab : ShuOsherTableau ℝ),
        TimeContract tab →
          ∀ (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (initial : Fin n → ℝ),
            (∀ (c : Fin n), initial c ∈ Set.Icc lo hi) →
              FirstOrderStageSafety Instances.burgers
                  (scalarComponents ℝ) (fun c => #[c]) (Periodic1D.cellIndex width area)
                  (Periodic1D.incidenceIndex width area)
                  (Instances.BurgersHLL.transfer Instances.BurgersHLL.line)
                  ownerExterior
                  (Instances.BurgersHLL.rate Instances.BurgersHLL.line) tab stageTime time
                  dt initial →
                ∀ (c : (Periodic1D.mesh width area).Cell),
                  firstOrderRun Instances.burgers
                      (scalarComponents ℝ) (fun c => #[c])
                      (Periodic1D.cellIndex width area)
                      (Periodic1D.incidenceIndex width area)
                      (Instances.BurgersHLL.transfer Instances.BurgersHLL.line)
                      ownerExterior tab stageTime time dt initial c ∈
                    Set.Icc lo hi

abbrev IndexedMem : Prop :=
  ∀ {n ni nb : ℕ} (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)
    {lo hi : ℝ},
    (∀ (c : Fin n), 0 < records.volume[c]) →
      IndexedClosure records →
        ∀ (exterior : ExteriorTrace ℝ (Indexed2D.mesh records topology) ℝ),
          BoundaryContract exterior (Set.Icc lo hi) →
            ∀ (tab : ShuOsherTableau ℝ),
              TimeContract tab →
                ∀ (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (initial : Fin n → ℝ),
                  (∀ (c : Fin n), initial c ∈ Set.Icc lo hi) →
                    FirstOrderStageSafety Instances.burgersDiagonal
                        (scalarComponents ℝ) (fun c => #[c])
                        (Indexed2D.cellIndex records topology)
                        (Indexed2D.incidenceIndex records topology)
                        (Instances.BurgersHLL.transfer Instances.BurgersHLL.diagonal)
                        exterior (Instances.BurgersHLL.rate Instances.BurgersHLL.diagonal)
                        tab stageTime time dt initial →
                      ∀ (c : (Indexed2D.mesh records topology).Cell),
                        firstOrderRun Instances.burgersDiagonal
                            (scalarComponents ℝ) (fun c => #[c])
                            (Indexed2D.cellIndex records topology)
                            (Indexed2D.incidenceIndex records topology)
                            (Instances.BurgersHLL.transfer Instances.BurgersHLL.diagonal)
                            exterior tab stageTime time dt initial c ∈
                          Set.Icc lo hi

abbrev PeriodicGridMem : Prop :=
  ∀ {N : ℕ} (h : 2 ≤ N) (shear : ℝ) {lo hi : ℝ} (tab : ShuOsherTableau ℝ),
    TimeContract tab →
    ∀ (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (initial : Fin (N * N) → ℝ),
      (∀ c, initial c ∈ Set.Icc lo hi) →
      let records := (Mesh2D.Periodic.generate h (fun n => (n : ℝ)) shear).mesh
      let topology := Periodic2D.generatedTopology N (fun i => (i : ℝ)) shear
      let cells := Indexed2D.cellIndex records topology
      let sides := Indexed2D.incidenceIndex records topology
      let model := Instances.burgersDiagonal (α := ℝ)
      let flux := Instances.BurgersHLL.transfer (Instances.BurgersHLL.diagonal (α := ℝ))
      let rate := Instances.BurgersHLL.rate (Instances.BurgersHLL.diagonal (α := ℝ))
      FirstOrderStageSafety model (scalarComponents ℝ) (fun c => #[c]) cells sides flux
        ownerExterior rate tab stageTime time dt initial →
      ∀ c, firstOrderRun model (scalarComponents ℝ) (fun c => #[c]) cells sides flux
        ownerExterior tab stageTime time dt initial c ∈ Set.Icc lo hi

abbrev PeriodicLineStepEq : Prop :=
  ∀ {n : ℕ} (width : Fin n → ℝ) (time dt : ℝ) (u : Fin n → ℝ),
    (Internal.advanceIndexedProfile Internal.ArithmeticProfile.canonical width 1
          Instances.burgers (scalarComponents ℝ) firstOrder
          (fun i => #[i]) (Instances.BurgersHLL.transfer Instances.BurgersHLL.line) time
          dt u).get =
      firstOrderStep Instances.burgers
        (scalarComponents ℝ) (fun i => #[i]) (Periodic1D.cellIndex width 1)
        (Periodic1D.incidenceIndex width 1)
        (Instances.BurgersHLL.transfer Instances.BurgersHLL.line)
        ownerExterior time dt u

abbrev PeriodicGridStepEq : Prop :=
  ∀ {N : ℕ} (h : 2 ≤ N) (shear time dt : ℝ) (u : Mesh2D.Values ℝ (N * N)),
    have records := (Mesh2D.Periodic.generate h (fun n => ↑n) shear).mesh;
    have topology := Periodic2D.generatedTopology N (fun n => ↑n) shear;
    have model := Instances.burgersDiagonal;
    have flux := Instances.BurgersHLL.transfer Instances.BurgersHLL.diagonal;
    Vector.get
        (Fixed2D.firstOrderStep records topology model (scalarComponents ℝ) flux 1 dt u
            (Vector.ofFn Fin.elim0)).1 =
      firstOrderStep model (scalarComponents ℝ) (fun i => #[i])
        (Indexed2D.cellIndex records topology) (Indexed2D.incidenceIndex records topology)
        flux ownerExterior time dt (Vector.get u)

abbrev IndexedFirstOrderStepEq : Prop :=
  ∀ {n ni nb : ℕ} {State : Type} (records : Mesh2D.Mesh ℝ n ni nb)
    (topology : Indexed2D.Topology ℝ n ni nb)
    (model : Model ℝ (Mesh2D.Area ℝ) State) (coords : Components ℝ State)
    (flux : NumericalTransfer (Mesh2D.Area ℝ) State) (time dt : ℝ)
    (u : Mesh2D.Values State n) (ext : Mesh2D.Values State nb),
    firstOrderStep model coords (fun c => #[c])
        (Indexed2D.cellIndex records topology) (Indexed2D.incidenceIndex records topology)
        flux (fixedExterior (Vector.get ext)) time dt (Vector.get u) =
      Vector.get (Fixed2D.firstOrderStep records topology model coords flux 1 dt u ext).1


abbrev FromSignalsEqual : Prop :=
  ∀ {α : Type} [Scalar α] [Preorder α] [DecidableLT α]
    (normal left right signal : α),
    Instances.BurgersHLL.fromSignals normal left right (signal, signal) = 0

abbrev SignalsEq : Prop :=
  ∀ (normal left right : ℝ),
    Instances.BurgersHLL.signals normal left right =
      (hllLeft normal left right,
        hllRight normal left right)

abbrev RateAbs : Prop :=
  ∀ {A : Type} [AddCommGroup A] (p : A →+ ℝ) (area : A) (l r : ℝ),
    burgersHLLRate p area l r = |p area| * max |l| |r|

abbrev Consistent : Prop :=
  ∀ {A : Type} [AddCommGroup A] (p : A →+ ℝ) (area : A) (u : ℝ),
    Instances.BurgersHLL.transfer (⇑p) area u u = p area * Scalar.burgersFlux u

abbrev Reversed : Prop :=
  ∀ {A : Type} [AddCommGroup A] (p : A →+ ℝ) (area : A) (l r : ℝ),
    Instances.BurgersHLL.transfer (⇑p) (-area) r l =
      -Instances.BurgersHLL.transfer (⇑p) area l r

abbrev ZeroRateOfCoincident : Prop :=
  ∀ {A : Type} [AddCommGroup A] (p : A →+ ℝ) (area : A) (l r : ℝ),
    hllLeft (p area) l r = hllRight (p area) l r →
      Instances.BurgersHLL.transfer (⇑p) area l r = 0 ∧
        Instances.BurgersHLL.rate (⇑p) area l r = 0

abbrev CellRatesEqSum : Prop :=
  ∀ {m : Mesh ℝ} (indices : CellIndex m) (coefficient : m.Face → ℝ) (cell : m.Cell),
    (cellRates indices 1 coefficient)[indices.slot cell] =
      (∑ k ∈ contrib m cell, coefficient k.face) / m.measure cell

abbrev GeneratedMeasures : Prop :=
  ∀ {N : ℕ} (h : 2 ≤ N) (shear : ℝ),
    let q : ℝ := 1 / (N : ℝ);
    (∀ (c : Fin (N * N)), (Mesh2D.Periodic.generate h (fun n => ↑n) shear).mesh.volume[c] = q * q) ∧
      ∀ (f : Fin (2 * (N * N))),
        (Mesh2D.Periodic.generate h (fun n => ↑n) shear).mesh.interior[f].area =
          if ((CFDLean.PeriodicMesh2D.faceIndex N).symm f).1 = 0 then (q, -(shear * q)) else (0, q)

abbrev DiagonalCheckedRateEq : Prop :=
  ∀ {n ni nb : ℕ} (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)
    (area : (Indexed2D.mesh records topology).Area) (left right : ℝ),
    diagonalFaceRate Instances.burgersDiagonal (fun _ => true) area left right =
      some (Instances.burgersDiagonal.speed area left right)

abbrev IndexedRusanovMem : Prop :=
  ∀ {n ni nb : ℕ} (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)
    {lo hi : ℝ},
    (∀ (c : Fin n), 0 < records.volume[c]) →
      IndexedClosure records →
        ∀ (time dt : ℝ) (initial : Mesh2D.Values ℝ n) (ext : Mesh2D.Values ℝ nb),
          (∀ (c : Fin n), Vector.get initial c ∈ Set.Icc lo hi) →
            (∀ (b : Fin nb), Vector.get ext b ∈ Set.Icc lo hi) →
              0 ≤ dt →
                FirstOrderCFL Instances.burgersDiagonal
                    (scalarComponents ℝ) (fun i => #[i])
                    (Indexed2D.cellIndex records topology)
                    (Indexed2D.incidenceIndex records topology)
                    (fixedExterior (Vector.get ext))
                    (fun a l r =>
                      (diagonalFaceRate Instances.burgersDiagonal (fun _ => true) a l
                            r).getD
                        0)
                    time dt (Vector.get initial) →
                  ∀ (c : Fin n),
                    Vector.get
                        (Fixed2D.firstOrderStep records topology Instances.burgersDiagonal
                            (scalarComponents ℝ) Instances.burgersDiagonalTransfer 1 dt
                            initial ext).1
                        c ∈
                      Set.Icc lo hi

abbrev DriverTableauxContract : Prop :=
  TimeContract feTableau ∧
    TimeContract (ssprk2Tableau 0) ∧
      TimeContract (ssprk3Tableau 0)

abbrev PeriodicGridBlendEq : Prop :=
  ∀ {N : ℕ} (h : 2 ≤ N) (shear a b : ℝ) (u v : Fin (N * N) → ℝ) (cell : Fin (N * N)),
    have records := (Mesh2D.Periodic.generate h (fun n => ↑n) shear).mesh;
    let mesh :=
      Indexed2D.mesh records (Periodic2D.generatedTopology N (fun n => ↑n) shear);
    have model := Instances.burgersDiagonal;
    (Array.zipWith (fun x y => model.add (model.scale a x) (model.scale b y)) (Array.ofFn u) (Array.ofFn v))[↑cell]? =
      some (blend (m := mesh) model a u b v cell)

end CFDLean.Verification.BlocksHLLXChallenge
