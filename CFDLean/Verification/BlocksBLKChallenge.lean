import CFDLean.Exec.FV.Contracts.Blocks.Extension.Paths
import CFDLean.Exec.FV.Contracts.Blocks.Instances.IndexedEuler
import CFDLean.Exec.FV.Contracts.Euler

/-! Exact-real first-order block contracts and Burgers HLL invariant-domain statements. -/

noncomputable section

namespace CFDLean.Verification.BlocksBLKChallenge

open CFDLean CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.FV.Contracts.Blocks
open scoped BigOperators

abbrev ScatterEqSignedSum : Prop :=
  ∀ {α S : Type} {m : Mesh α} (indices : CellIndex m) [AddCommGroup S]
    (model : Model α m.Area S),
    model.zero = 0 →
      (model.add = fun x1 x2 => x1 + x2) →
        (model.sub = fun x1 x2 => x1 - x2) →
          ∀ (flux : m.Face → S) (c : m.Cell),
            scatter model indices flux c =
              ∑ k ∈ contrib m c, k.orient (flux k.face)

abbrev FirstOrderDecomposition : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
    (model : Model ℝ m.Area S) (components : Components ℝ S)
    (stencil : m.Cell → Array m.Cell) (cells : CellIndex m)
    (incidences : IncidenceIndex m) (flux : NumericalTransfer m.Area S)
    (exterior : ExteriorTrace ℝ m S),
    StateOps model →
      ∀ (time dt : ℝ) (u : CellField m S) (c : m.Cell) (central : ℝ)
        (μ : Contribution m → ℝ)
        (w : Contribution m → S),
        0 < m.measure c →
          0 ≤ dt →
            ∑ k ∈ contrib m c, k.orient (model.flux (m.area k.face) (u c)) = 0 →
              SelectedRoundTripAt model components stencil u c →
                (∀ k ∈ contrib m c,
                    0 ≤ μ k ∧
                      Witness model components stencil cells incidences flux exterior
                        time u central k (μ k) (w k)) →
                  dt * ∑ k ∈ contrib m c, μ k ≤ m.measure c →
                    have ratio := dt / m.measure c;
                    have total := ∑ k ∈ contrib m c, μ k;
                    have stay := 1 - ratio * total;
                    firstOrderStep model components stencil cells incidences flux
                          exterior time dt u c =
                        stay • u c + ∑ k ∈ contrib m c, (ratio * μ k) • w k ∧
                      0 ≤ stay ∧
                        (∀ k ∈ contrib m c, 0 ≤ ratio * μ k) ∧
                          stay + ∑ k ∈ contrib m c, ratio * μ k = 1

abbrev FirstOrderCellMem : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
    (model : Model ℝ m.Area S) (components : Components ℝ S)
    (stencil : m.Cell → Array m.Cell) (cells : CellIndex m)
    (incidences : IncidenceIndex m) (flux : NumericalTransfer m.Area S)
    (exterior : ExteriorTrace ℝ m S) {K : Set S},
    StateOps model →
      Convex ℝ K →
        ∀ (time dt : ℝ) (u : CellField m S) (c : m.Cell) (central : ℝ)
          (μ : Contribution m → ℝ)
          (w : Contribution m → S),
          0 < m.measure c →
            0 ≤ dt →
              u c ∈ K →
                ∑ k ∈ contrib m c, k.orient (model.flux (m.area k.face) (u c)) = 0 →
                  SelectedRoundTripAt model components stencil u c →
                    (∀ k ∈ contrib m c,
                        0 ≤ μ k ∧
                          w k ∈ K ∧
                            Witness model components stencil cells incidences flux
                              exterior time u central k (μ k) (w k)) →
                      dt * ∑ k ∈ contrib m c, μ k ≤ m.measure c →
                        firstOrderStep model components stencil cells incidences flux
                            exterior time dt u c ∈
                          K

abbrev PeriodicScatterAgrees : Prop :=
  ∀ {n : ℕ} (width : Fin n → ℝ) (area : ℝ) {X : Type} [AddCommGroup X] (flux : Fin n → X) (c : Fin n),
    Periodic1D.gather (fun x1 x2 => x1 - x2) flux c =
      ∑ k ∈ contrib (Periodic1D.mesh width area) c,
        k.orient (flux k.face)

abbrev IndexedScatterAgrees : Prop :=
  ∀ {α S : Type} {n ni nb : ℕ} [AddCommGroup S] (records : Mesh2D.Mesh α n ni nb)
    (topology : Indexed2D.Topology α n ni nb) (inside : Mesh2D.Values S ni)
    (outside : Mesh2D.Values S nb) (c : Fin n),
    (Mesh2D.scatter records inside outside)[c] =
      ∑ k ∈ contrib (Indexed2D.mesh records topology) c,
        k.orient (Indexed2D.faceValues (Vector.get inside) (Vector.get outside) k.face)

abbrev FirstOrderMem : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
    (model : Model ℝ m.Area S) (components : Components ℝ S)
    (stencil : m.Cell → Array m.Cell) (cells : CellIndex m)
    (incidences : IncidenceIndex m) (flux : NumericalTransfer m.Area S)
    (exterior : ExteriorTrace ℝ m S) [AddCommGroup m.Area] {K : Set S}
    {rate : m.Area → S → S → ℝ} {central : ℝ},
    ModelContract model K →
      FluxContract model K flux rate central →
        MeshContract m →
          BoundaryContract exterior K →
            ∀ (time dt : ℝ) (u : CellField m S),
              0 ≤ dt →
                (∀ (c : m.Cell), u c ∈ K) →
                  (∀ (c : m.Cell), SelectedRoundTripAt model components stencil u c) →
                    FirstOrderCFL model components stencil cells incidences exterior rate
                        time dt u →
                      ∀ (c : m.Cell),
                        firstOrderStep model components stencil cells incidences flux
                            exterior time dt u c ∈
                          K

abbrev CellRateSumsEqContrib : Prop :=
  ∀ {α : Type} {m : Mesh α} (indices : CellIndex m) [AddCommMonoid α]
    (rate : m.Face → α) (c : m.Cell),
    (cellRateSums indices rate)[indices.slot c] =
      ∑ k ∈ contrib m c, rate k.face

abbrev RunTableauPreserves : Prop :=
  ∀ {T X : Type} (tab : ShuOsherTableau ℝ),
    TimeContract tab →
      ∀ (stageTime : ℝ → T → T → T) (forward : FEAction Id (Fin tab.count) T X)
        (mix : BlendAction Id (Fin tab.count) ℝ X) (P : X → Prop)
        (safe : Fin tab.count → T → T → X → Prop) (time dt : T) (initial : X),
        P initial →
          (∀ (label : Fin tab.count) (stage dt : T) (x : X), P x → safe label stage dt x → P (forward label stage dt x)) →
            (∀ (label : Fin tab.count) (a : ℝ) (l : X) (b : ℝ) (r : X),
                0 ≤ a → 0 ≤ b → a + b = 1 → P l → P r → P (mix label a l b r)) →
              StageSafety tab stageTime forward mix safe time dt initial →
                P (runTableau tab stageTime forward mix time dt initial)

abbrev FeTimeContract : Prop :=
  TimeContract feTableau

abbrev Ssprk2TimeContract : Prop :=
  TimeContract (ssprk2Tableau 1)

abbrev Ssprk3TimeContract : Prop :=
  TimeContract (ssprk3Tableau 1)

abbrev Ssprk2StageSafety : Prop :=
  ∀ {X : Type} (step : X → X) (mix : ℝ → X → ℝ → X → X) (safe : X → Prop) (u : X),
    safe u →
      safe (step u) →
        StageSafety (ssprk2Tableau 1) (fun _ _ _ => ())
          (fun _ _ _ => step) (fun _ => mix) (fun _ _ _ => safe) () () u

abbrev Ssprk3StageSafety : Prop :=
  ∀ {X : Type} (step : X → X) (mix : ℝ → X → ℝ → X → X) (safe : X → Prop) (u : X),
    safe u →
      safe (step u) →
        safe (mix (3 / 4) u (1 / 4) (step (step u))) →
          StageSafety (ssprk3Tableau 1) (fun _ _ _ => ())
            (fun _ _ _ => step) (fun _ => mix) (fun _ _ _ => safe) () () u

abbrev FirstOrderRunMem : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
    (model : Model ℝ m.Area S) (components : Components ℝ S)
    (stencil : m.Cell → Array m.Cell) (cells : CellIndex m)
    (incidences : IncidenceIndex m) (flux : NumericalTransfer m.Area S)
    (exterior : ExteriorTrace ℝ m S) [AddCommGroup m.Area] {K : Set S}
    {rate : m.Area → S → S → ℝ} {central : ℝ},
    ModelContract model K →
      FluxContract model K flux rate central →
        MeshContract m →
          BoundaryContract exterior K →
            ∀ (tab : ShuOsherTableau ℝ),
              TimeContract tab →
                ∀ (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (initial : CellField m S),
                  (∀ (c : m.Cell), initial c ∈ K) →
                    FirstOrderStageSafety model components stencil cells incidences flux
                        exterior rate tab stageTime time dt initial →
                      ∀ (c : m.Cell),
                        firstOrderRun model components stencil cells incidences flux
                            exterior tab stageTime time dt initial c ∈
                          K

abbrev RusanovFluxContract : Prop :=
  ∀ {A S : Type} [AddCommGroup S] [Module ℝ S] (model : Model ℝ A S),
    StateOps model →
      ∀ (K : Set S),
        (∀ (a : A) {L R : S}, L ∈ K → R ∈ K → 0 ≤ model.speed a L R) →
          (∀ (a : A) {L R : S}, L ∈ K → R ∈ K → model.speed a L R = 0 → model.flux a L = model.flux a R) →
            (∀ (a : A) {L R : S},
                L ∈ K → R ∈ K → 0 < model.speed a L R → faceBar model a L R ∈ K) →
              FluxContract model K (rusanov model (1 / 2)) model.speed 1

abbrev AdvectionFluxContract : Prop :=
  ∀ (velocity : ℝ) (K : Set ℝ),
    FluxContract (Instances.advection velocity) K
      (upwind fun x => velocity * x) (fun a _ _ => |velocity * a|) 1

abbrev Advection2DFluxContract : Prop :=
  ∀ (velocity : Mesh2D.Area ℝ) (K : Set ℝ),
    FluxContract (Periodic2D.advectionModel velocity) K
      (upwind (Mesh2D.PeriodicMUSCL.dotPair velocity))
      (fun a _ _ => |Mesh2D.PeriodicMUSCL.dotPair velocity a|) 1

abbrev BurgersFluxContract : Prop :=
  ∀ (lo hi : ℝ),
    FluxContract Instances.burgers (Set.Icc lo hi)
      (rusanov Instances.burgers (1 / 2)) Instances.burgers.speed 1

abbrev Burgers2DFluxContract : Prop :=
  ∀ (lo hi : ℝ),
    FluxContract Instances.burgersDiagonal (Set.Icc lo hi)
      Instances.burgersDiagonalTransfer Instances.burgersDiagonal.speed 1

abbrev AdvectionModelContract : Prop :=
  ∀ (velocity : ℝ) {K : Set ℝ},
    Convex ℝ K → ModelContract (Instances.advection velocity) K

abbrev Advection2DModelContract : Prop :=
  ∀ (velocity : Mesh2D.Area ℝ) {K : Set ℝ},
    Convex ℝ K → ModelContract (Periodic2D.advectionModel velocity) K

abbrev BurgersModelContract : Prop :=
  ∀ (lo hi : ℝ), ModelContract Instances.burgers (Set.Icc lo hi)

abbrev Burgers2DModelContract : Prop :=
  ∀ (lo hi : ℝ), ModelContract Instances.burgersDiagonal (Set.Icc lo hi)

abbrev Euler2DModelContract : Prop :=
  ∀ (γ : ℝ),
    1 < γ →
      ∀ (test : Mesh2D.Euler.State ℝ → Bool),
        ModelContract (euler2DModel γ test)
          (euler2DDomain γ)

abbrev Euler2DFluxContract : Prop :=
  ∀ (γ : ℝ),
    1 < γ →
      ∀ (test : Mesh2D.Euler.State ℝ → Bool),
        FluxContract (euler2DModel γ test)
          (euler2DDomain γ) (euler2DTransfer γ test)
          (euler2DSplitRate γ test) (1 / 2)

abbrev Periodic1DMeshContract : Prop :=
  ∀ {n : ℕ} (width : Fin n → ℝ) (area : ℝ),
    (∀ (c : Fin n), 0 < width c) →
      MeshContract (Periodic1D.mesh width area)

abbrev IndexedMeshContract : Prop :=
  ∀ {n ni nb : ℕ} (records : Mesh2D.Mesh ℝ n ni nb)
    (topology : Indexed2D.Topology ℝ n ni nb),
    (∀ (c : Fin n), 0 < records.volume[c]) →
      IndexedClosure records →
        MeshContract (Indexed2D.mesh records topology)

abbrev GeneratedPeriodic2DMeshContract : Prop :=
  ∀ {N : ℕ} (h : 2 ≤ N) (shear : ℝ),
    MeshContract
      (Indexed2D.mesh (Mesh2D.PeriodicMUSCL.realMesh h shear)
        (Periodic2D.generatedTopology N (fun i => ↑i) shear))

abbrev FixedExteriorContract : Prop :=
  ∀ {T S : Type} {m : Mesh ℝ} {K : Set S} (ext : m.BoundaryTag → S),
    (∀ (tag : m.BoundaryTag), ext tag ∈ K) →
      BoundaryContract (T := T) (fixedExterior (m := m) ext) K

abbrev OwnerExteriorContract : Prop :=
  ∀ {T S : Type} {m : Mesh ℝ} (K : Set S),
    BoundaryContract (T := T) (ownerExterior (m := m)) K

abbrev IndexedOwnerPairEq : Prop :=
  ∀ {n ni nb : ℕ} {S : Type} [AddCommGroup S] [Module ℝ S] (records : Mesh2D.Mesh ℝ n ni nb)
    (topology : Indexed2D.Topology ℝ n ni nb)
    (model : Model ℝ (Mesh2D.Area ℝ) S) (components : Components ℝ S)
    (stencil : Fin n → Array (Fin n)) (time : ℝ) (u : Fin n → S),
    (∀ (c : (Indexed2D.mesh records topology).Cell),
        SelectedRoundTripAt model components stencil u c) →
      ∀ (f : Indexed2D.Face ni nb),
        firstOrderPair model components stencil
            (Indexed2D.cellIndex records topology)
            (Indexed2D.incidenceIndex records topology) ownerExterior
            time u f =
          firstOrderPair model components stencil
            (Indexed2D.cellIndex records topology)
            (Indexed2D.incidenceIndex records topology)
            (fixedExterior
              (Vector.get (indexedOwnerMeans records u)))
            time u f

abbrev AdvanceRusanovMem : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {n : ℕ} (width : Fin n → ℝ)
    (model : Model ℝ ℝ S) {coordinates : Components ℝ S}
    {stencil : Fin n → Array (Fin n)},
    Contracts.RealStateOps model →
      ∀ {K : Set S},
        Convex ℝ K →
          ∀ (time dt : ℝ) (u : Fin n → S),
            Contracts.SelectedRoundTrip model coordinates stencil u →
              ∀ (c : Fin n),
                0 < width c →
                  0 ≤ dt →
                    (∀ (i : Fin n), u i ∈ K) →
                      (∀ (i : Fin n), 0 ≤ model.speed 1 (u i) (u (nextIdx i))) →
                        (∀ (i : Fin n),
                            model.speed 1 (u i) (u (nextIdx i)) = 0 →
                              model.flux 1 (u i) = model.flux 1 (u (nextIdx i))) →
                          (∀ (i : Fin n),
                              0 < model.speed 1 (u i) (u (nextIdx i)) →
                                Contracts.barState model 1 (u i) (u (nextIdx i)) ∈ K) →
                            dt *
                                  (model.speed 1 (u (prevIdx c)) (u c) +
                                    model.speed 1 (u c) (u (nextIdx c))) ≤
                                width c →
                              (Periodic1D.advancePeriodic width 1 model coordinates
                                      firstOrder stencil (rusanov model (1 / 2)) time dt
                                      u).get
                                  c ∈
                                K

abbrev EulerAdmissible : Prop :=
  ∀ {n : ℕ} (γ dx dt : ℝ),
    1 < γ →
      0 < dx →
        0 ≤ dt →
          ∀ (u : Fin n → CFDLean.Vector 3),
            (∀ (c : Fin n), CFDLean.Conservative.Admissible γ (CFDLean.Euler1D.decode (u c))) →
              Contracts.eulerCFL γ dx dt u →
                ∀ (c : Fin n),
                  CFDLean.Conservative.Admissible γ
                    (CFDLean.Euler1D.decode (Contracts.eulerStep γ dx dt u c))

abbrev Ssprk2Mem : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {n : ℕ} (model : Model ℝ ℝ S),
    Contracts.RealStateOps model →
      ∀ {K : Set S},
        Convex ℝ K →
          ∀ (E : (Fin n → S) → Fin n → S) (safe : (Fin n → S) → Prop),
            (∀ (v : Fin n → S), (∀ (i : Fin n), v i ∈ K) → safe v → ∀ (i : Fin n), E v i ∈ K) →
              ∀ (u : Fin n → S),
                (∀ (i : Fin n), u i ∈ K) →
                  safe u →
                    safe (E u) →
                      ∀ (c : Fin n),
                        runTableau (M := Id) (ssprk2Tableau (1 : ℝ)) (T := Unit) (fun _ _ _ => ())
                            (fun _ _ _ => E) (fun _ => blend (m := Periodic1D.mesh (fun _ : Fin n => (1 : ℝ)) 1) model) () () u c ∈
                          K

abbrev Ssprk3Mem : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {n : ℕ} (model : Model ℝ ℝ S),
    Contracts.RealStateOps model →
      ∀ {K : Set S},
        Convex ℝ K →
          ∀ (E : (Fin n → S) → Fin n → S) (safe : (Fin n → S) → Prop),
            (∀ (v : Fin n → S), (∀ (i : Fin n), v i ∈ K) → safe v → ∀ (i : Fin n), E v i ∈ K) →
              ∀ (u : Fin n → S),
                (∀ (i : Fin n), u i ∈ K) →
                  safe u →
                    safe (E u) →
                      safe (blend (m := Periodic1D.mesh (fun _ : Fin n => (1 : ℝ)) 1) model (3 / 4) u (1 / 4) (E (E u))) →
                        ∀ (c : Fin n),
                          runTableau (M := Id) (ssprk3Tableau (1 : ℝ)) (T := Unit) (fun _ _ _ => ())
                              (fun _ _ _ => E) (fun _ => blend (m := Periodic1D.mesh (fun _ : Fin n => (1 : ℝ)) 1) model) () () u c ∈
                            K

abbrev IndexedEulerFirstOrderStepEq : Prop :=
  ∀ {n ni nb : ℕ} (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)
    (γ : ℝ) (test : Mesh2D.Euler.State ℝ → Bool) (time dt : ℝ)
    (u : Mesh2D.Values (Mesh2D.Euler.State ℝ) n)
    (ext : Mesh2D.Values (Mesh2D.Euler.State ℝ) nb),
    firstOrderStep (euler2DModel γ test)
        (conservedComponents ℝ 4) (fun c => #[c]) (Indexed2D.cellIndex records topology)
        (Indexed2D.incidenceIndex records topology)
        (euler2DTransfer γ test)
        (fixedExterior (Vector.get ext)) time dt (Vector.get u) =
      Vector.get
        (Fixed2D.firstOrderStep records topology (euler2DModel γ test)
            (conservedComponents ℝ 4) (euler2DTransfer γ test) 1 dt u
            ext).1

abbrev IndexedEulerFixedMem : Prop :=
  ∀ {n ni nb : ℕ} (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)
    (γ : ℝ) (test : Mesh2D.Euler.State ℝ → Bool),
    1 < γ →
      (∀ (c : Fin n), 0 < records.volume[c]) →
        IndexedClosure records →
          ∀ (time dt : ℝ) (u : Mesh2D.Values (Mesh2D.Euler.State ℝ) n)
            (ext : Mesh2D.Values (Mesh2D.Euler.State ℝ) nb),
            (∀ (c : Fin n), Vector.get u c ∈ euler2DDomain γ) →
              (∀ (b : Fin nb), Vector.get ext b ∈ euler2DDomain γ) →
                0 ≤ dt →
                  indexedEulerCFL records topology γ test
                      (fixedExterior (Vector.get ext)) time dt (Vector.get u) →
                    ∀ (c : Fin n),
                      Vector.get
                          (Fixed2D.firstOrderStep records topology
                              (euler2DModel γ test)
                              (conservedComponents ℝ 4)
                              (euler2DTransfer γ test) 1 dt u ext).1
                          c ∈
                        euler2DDomain γ

abbrev IndexedEulerOwnerMem : Prop :=
  ∀ {n ni nb : ℕ} (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)
    (γ : ℝ) (test : Mesh2D.Euler.State ℝ → Bool),
    1 < γ →
      (∀ (c : Fin n), 0 < records.volume[c]) →
        IndexedClosure records →
          ∀ (time dt : ℝ) (u : Mesh2D.Values (Mesh2D.Euler.State ℝ) n),
            (∀ (c : Fin n), Vector.get u c ∈ euler2DDomain γ) →
              0 ≤ dt →
                indexedEulerCFL records topology γ test
                    ownerExterior time dt (Vector.get u) →
                  ∀ (c : Fin n),
                    Vector.get
                        (Fixed2D.firstOrderStep records topology
                            (euler2DModel γ test)
                            (conservedComponents ℝ 4)
                            (euler2DTransfer γ test) 1 dt u
                            (indexedOwnerMeans records (Vector.get u))).1
                        c ∈
                      euler2DDomain γ

abbrev IndexedEulerStepMem : Prop :=
  ∀ {n ni nb : ℕ} (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)
    (γ : ℝ) (test : Mesh2D.Euler.State ℝ → Bool),
    1 < γ →
      (∀ (c : Fin n), 0 < records.volume[c]) →
        IndexedClosure records →
          ∀ (time dt : ℝ) (u : Mesh2D.Values (Mesh2D.Euler.State ℝ) n)
            (ext : Mesh2D.Values (Mesh2D.Euler.State ℝ) nb),
            (∀ (c : Fin n), Vector.get u c ∈ euler2DDomain γ) →
              (∀ (b : Fin nb), Vector.get ext b ∈ euler2DDomain γ) →
                0 ≤ dt →
                  indexedEulerCFL records topology γ test
                      (fixedExterior (Vector.get ext)) time dt (Vector.get u) →
                    ∀ (c : Fin n),
                      Vector.get
                          (Mesh2D.step records (euler2DModel γ test).scale
                            (euler2DTransfer γ test) dt u ext)
                          c ∈
                        euler2DDomain γ

abbrev IndexedEulerSsprk2Mem : Prop :=
  ∀ {n ni nb : ℕ} (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)
    (γ : ℝ) (test : Mesh2D.Euler.State ℝ → Bool),
    1 < γ →
      (∀ (c : Fin n), 0 < records.volume[c]) →
        IndexedClosure records →
          ∀
            (exterior :
              ExteriorTrace ℝ (Indexed2D.mesh records topology)
                (Mesh2D.Euler.State ℝ)),
            BoundaryContract exterior
                (euler2DDomain γ) →
              ∀ (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (u : Fin n → Mesh2D.Euler.State ℝ),
                (∀ (c : Fin n), u c ∈ euler2DDomain γ) →
                  indexedEulerStageSafety records topology γ test exterior
                      (ssprk2Tableau 1) stageTime time dt u →
                    ∀ (c : Fin n),
                      indexedEulerRun records topology γ test exterior
                          (ssprk2Tableau 1) stageTime time dt u c ∈
                        euler2DDomain γ

abbrev IndexedEulerSsprk3Mem : Prop :=
  ∀ {n ni nb : ℕ} (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)
    (γ : ℝ) (test : Mesh2D.Euler.State ℝ → Bool),
    1 < γ →
      (∀ (c : Fin n), 0 < records.volume[c]) →
        IndexedClosure records →
          ∀
            (exterior :
              ExteriorTrace ℝ (Indexed2D.mesh records topology)
                (Mesh2D.Euler.State ℝ)),
            BoundaryContract exterior
                (euler2DDomain γ) →
              ∀ (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (u : Fin n → Mesh2D.Euler.State ℝ),
                (∀ (c : Fin n), u c ∈ euler2DDomain γ) →
                  indexedEulerStageSafety records topology γ test exterior
                      (ssprk3Tableau 1) stageTime time dt u →
                    ∀ (c : Fin n),
                      indexedEulerRun records topology γ test exterior
                          (ssprk3Tableau 1) stageTime time dt u c ∈
                        euler2DDomain γ

abbrev BurgersHLLWaveBounds : Prop :=
  ∀ (normal L R u : ℝ),
    u ∈ Set.Icc (min L R) (max L R) →
      hllLeft normal L R ≤ normal * u ∧
        normal * u ≤ hllRight normal L R

abbrev BurgersHLLFluxContract : Prop :=
  ∀ {A : Type} [AddCommGroup A] (projection : A →+ ℝ) (model : Model ℝ A ℝ),
    (∀ (a : A) (u : ℝ), model.flux a u = projection a * Scalar.burgersFlux u) →
      ∀ (lo hi : ℝ),
        FluxContract model (Set.Icc lo hi)
          (burgersHLL projection)
          (burgersHLLRate projection) 1

abbrev BurgersHLLAsymmetric : Prop :=
  burgersHLL lineBurgersProjection 1 1 2 = 1 / 2 ∧
    rusanov (Instances.burgers (α := ℝ)) (1 / 2) 1 1 2 = 1 / 4

abbrev BurgersHLLRunMem : Prop :=
  ∀ {m : Mesh ℝ} [AddCommGroup m.Area] (projection : m.Area →+ ℝ)
    (model : Model ℝ m.Area ℝ) (components : Components ℝ ℝ)
    (stencil : m.Cell → Array m.Cell) (cells : CellIndex m)
    (incidences : IncidenceIndex m) (exterior : ExteriorTrace ℝ m ℝ) {lo hi : ℝ},
    ModelContract model (Set.Icc lo hi) →
      (∀ (a : m.Area) (u : ℝ), model.flux a u = projection a * Scalar.burgersFlux u) →
        MeshContract m →
          BoundaryContract exterior (Set.Icc lo hi) →
            ∀ (tab : ShuOsherTableau ℝ),
              TimeContract tab →
                ∀ (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (initial : CellField m ℝ),
                  (∀ (c : m.Cell), initial c ∈ Set.Icc lo hi) →
                    FirstOrderStageSafety model components stencil cells incidences
                        (burgersHLL projection) exterior
                        (burgersHLLRate projection) tab stageTime time dt initial →
                      ∀ (c : m.Cell),
                        firstOrderRun model components stencil cells incidences
                            (burgersHLL projection) exterior tab stageTime time dt
                            initial c ∈
                          Set.Icc lo hi

abbrev BurgersHLLStandardTableauContract : Prop :=
  ∀ (tab : ShuOsherTableau ℝ),
    tab = feTableau ∨ tab = ssprk2Tableau 1 ∨ tab = ssprk3Tableau 1 →
      TimeContract tab

abbrev BurgersHLLPeriodicLineMem : Prop :=
  ∀ {n : ℕ} (width : Fin n → ℝ) (area : ℝ) {lo hi : ℝ},
    (∀ (c : Fin n), 0 < width c) →
      ∀ (tab : ShuOsherTableau ℝ),
        TimeContract tab →
          ∀ (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (initial : Fin n → ℝ),
            (∀ (c : Fin n), initial c ∈ Set.Icc lo hi) →
              FirstOrderStageSafety Instances.burgers
                  (scalarComponents ℝ) (fun c => #[c]) (Periodic1D.cellIndex width area)
                  (Periodic1D.incidenceIndex width area)
                  (burgersHLL lineBurgersProjection)
                  ownerExterior
                  (burgersHLLRate lineBurgersProjection)
                  tab stageTime time dt initial →
                ∀ (c : (Periodic1D.mesh width area).Cell),
                  firstOrderRun Instances.burgers
                      (scalarComponents ℝ) (fun c => #[c])
                      (Periodic1D.cellIndex width area)
                      (Periodic1D.incidenceIndex width area)
                      (burgersHLL lineBurgersProjection)
                      ownerExterior tab stageTime time dt initial c ∈
                    Set.Icc lo hi

abbrev BurgersHLLIndexedMem : Prop :=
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
                        (burgersHLL
                          diagonalBurgersProjection)
                        exterior
                        (burgersHLLRate
                          diagonalBurgersProjection)
                        tab stageTime time dt initial →
                      ∀ (c : (Indexed2D.mesh records topology).Cell),
                        firstOrderRun Instances.burgersDiagonal
                            (scalarComponents ℝ) (fun c => #[c])
                            (Indexed2D.cellIndex records topology)
                            (Indexed2D.incidenceIndex records topology)
                            (burgersHLL
                              diagonalBurgersProjection)
                            exterior tab stageTime time dt initial c ∈
                          Set.Icc lo hi

abbrev BurgersHLLPeriodicGridMem : Prop :=
  ∀ {N : ℕ} (h : 2 ≤ N) (shear : ℝ) {lo hi : ℝ} (tab : ShuOsherTableau ℝ),
    TimeContract tab →
      ∀ (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (initial : Fin (N * N) → ℝ),
        (∀ (c : Fin (N * N)), initial c ∈ Set.Icc lo hi) →
          FirstOrderStageSafety Instances.burgersDiagonal
              (scalarComponents ℝ) (fun c => #[c])
              (Indexed2D.cellIndex (Mesh2D.PeriodicMUSCL.realMesh h shear)
                (Periodic2D.generatedTopology N (fun i => ↑i) shear))
              (Indexed2D.incidenceIndex (Mesh2D.PeriodicMUSCL.realMesh h shear)
                (Periodic2D.generatedTopology N (fun i => ↑i) shear))
              (burgersHLL diagonalBurgersProjection)
              ownerExterior
              (burgersHLLRate diagonalBurgersProjection)
              tab stageTime time dt initial →
            ∀
              (c :
                (Indexed2D.mesh (Mesh2D.PeriodicMUSCL.realMesh h shear)
                    (Periodic2D.generatedTopology N (fun i => ↑i) shear)).Cell),
              firstOrderRun Instances.burgersDiagonal
                  (scalarComponents ℝ) (fun c => #[c])
                  (Indexed2D.cellIndex (Mesh2D.PeriodicMUSCL.realMesh h shear)
                    (Periodic2D.generatedTopology N (fun i => ↑i) shear))
                  (Indexed2D.incidenceIndex (Mesh2D.PeriodicMUSCL.realMesh h shear)
                    (Periodic2D.generatedTopology N (fun i => ↑i) shear))
                  (burgersHLL diagonalBurgersProjection)
                  ownerExterior tab stageTime time dt initial c ∈
                Set.Icc lo hi

abbrev SignedUpwindFluxContract : Prop :=
  ∀ {A : Type} (model : Model ℝ A ℝ) (normal : A → ℝ),
    (∀ (a : A) (u : ℝ), model.flux a u = normal a * u) →
      ∀ (K : Set ℝ),
        FluxContract model K (upwind normal) (fun a _ _ => |normal a|)
          1

/-! The headline statements spell out the model, flux, geometry, CFL and stage conditions.
Their operators still use the pinned solver definitions, including `firstOrderStep`,
`firstOrderPair`, `firstOrderRun`, `runTableau.evaluate` (the stage-prefix evaluator),
`blend`, `burgersHLL` and `burgersHLLRate`. -/

abbrev StateIdentities {A S : Type} [AddCommGroup S] [Module ℝ S] (model : Model ℝ A S) : Prop :=
  model.zero = 0 ∧ model.add = (· + ·) ∧ model.sub = (· - ·) ∧ model.scale = (· • ·)

abbrev FluxSplits {A S : Type} [AddCommGroup S] [Module ℝ S]
    (model : Model ℝ A S) (K : Set S) (flux : NumericalTransfer A S)
    (rate : A → S → S → ℝ) (central : ℝ) : Prop :=
  (∀ a {L R}, L ∈ K → R ∈ K → 0 ≤ rate a L R) ∧
  (∀ a {L R}, L ∈ K → R ∈ K →
    ∃ μ ∈ Set.Icc 0 (rate a L R), ∃ w ∈ K, flux a L R = central • model.flux a L + μ • (L - w)) ∧
  (∀ a {L R}, L ∈ K → R ∈ K →
    ∃ μ ∈ Set.Icc 0 (rate a L R), ∃ w ∈ K, flux a L R = central • model.flux a R - μ • (R - w))

abbrev PositiveClosedGeometry (m : Mesh ℝ) [AddCommGroup m.Area] : Prop :=
  (∀ c, 0 < m.measure c) ∧ (∀ c, ∑ k ∈ contrib m c, k.orient (m.area k.face) = 0)

abbrev ExteriorInDomain {m : Mesh ℝ} {S : Type} (exterior : ExteriorTrace ℝ m S) (K : Set S) : Prop :=
  ∀ time face tag {u}, u ∈ K → exterior time face tag u ∈ K

abbrev CoordinateRoundTrip {m : Mesh ℝ} {S : Type}
    (model : Model ℝ m.Area S) (components : Components ℝ S) (stencil : m.Cell → Array m.Cell)
    (u : CellField m S) : Prop :=
  ∀ c, SelectedRoundTripAt model components stencil u c

abbrev ContributionBound {m : Mesh ℝ} {S : Type}
    (model : Model ℝ m.Area S) (components : Components ℝ S) (stencil : m.Cell → Array m.Cell)
    (cells : CellIndex m) (incidences : IncidenceIndex m) (exterior : ExteriorTrace ℝ m S)
    (rate : m.Area → S → S → ℝ) (time dt : ℝ) (u : CellField m S) : Prop :=
  ∀ c, dt * (∑ k ∈ contrib m c,
    let (L, R) := firstOrderPair model components stencil cells incidences exterior time u k.face
    rate (m.area k.face) L R) ≤ m.measure c

abbrev FirstOrderMemUnfolded : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
    (model : Model ℝ m.Area S) (components : Components ℝ S)
    (stencil : m.Cell → Array m.Cell) (cells : CellIndex m) (incidences : IncidenceIndex m)
    (flux : NumericalTransfer m.Area S) (exterior : ExteriorTrace ℝ m S) [AddCommGroup m.Area]
    {K : Set S} {rate : m.Area → S → S → ℝ} {central : ℝ},
    StateIdentities model → Convex ℝ K →
    (∀ a b u, model.flux (a + b) u = model.flux a u + model.flux b u) →
    FluxSplits model K flux rate central → PositiveClosedGeometry m → ExteriorInDomain exterior K →
    ∀ (time dt : ℝ) (u : CellField m S), 0 ≤ dt → (∀ c, u c ∈ K) →
    CoordinateRoundTrip model components stencil u →
    ContributionBound model components stencil cells incidences exterior rate time dt u →
    ∀ c, firstOrderStep model components stencil cells incidences flux exterior time dt u c ∈ K

abbrev ConvexTableauBlends (tab : ShuOsherTableau ℝ) : Prop :=
  ∀ label, match tab.instruction label with
    | .fe _ _ => True
    | .blend a _ b _ => 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1

abbrev ExecutedStageBounds {m : Mesh ℝ} {S : Type}
    (model : Model ℝ m.Area S) (components : Components ℝ S) (stencil : m.Cell → Array m.Cell)
    (cells : CellIndex m) (incidences : IncidenceIndex m) (flux : NumericalTransfer m.Area S)
    (exterior : ExteriorTrace ℝ m S) (rate : m.Area → S → S → ℝ) (tab : ShuOsherTableau ℝ)
    (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (initial : CellField m S) : Prop :=
  ∀ label offset input, tab.instruction label = .fe offset input →
    let previous : _root_.Vector (CellField m S) (label.val + 1) :=
      runTableau.evaluate (M := Id) tab stageTime
        (fun _ => firstOrderStep model components stencil cells incidences flux exterior)
        (fun _ => blend model) time dt initial label.val label.isLt.le
    let u := previous.get input
    0 ≤ dt ∧ CoordinateRoundTrip model components stencil u ∧
      ContributionBound model components stencil cells incidences exterior rate (stageTime offset time dt) dt u

abbrev FirstOrderRunMemUnfolded : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
    (model : Model ℝ m.Area S) (components : Components ℝ S)
    (stencil : m.Cell → Array m.Cell) (cells : CellIndex m) (incidences : IncidenceIndex m)
    (flux : NumericalTransfer m.Area S) (exterior : ExteriorTrace ℝ m S) [AddCommGroup m.Area]
    {K : Set S} {rate : m.Area → S → S → ℝ} {central : ℝ},
    StateIdentities model → Convex ℝ K →
    (∀ a b u, model.flux (a + b) u = model.flux a u + model.flux b u) →
    FluxSplits model K flux rate central → PositiveClosedGeometry m → ExteriorInDomain exterior K →
    ∀ (tab : ShuOsherTableau ℝ), ConvexTableauBlends tab →
    ∀ (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (initial : CellField m S),
    (∀ c, initial c ∈ K) →
    ExecutedStageBounds model components stencil cells incidences flux exterior rate tab stageTime time dt initial →
    ∀ c, firstOrderRun model components stencil cells incidences flux exterior tab stageTime time dt initial c ∈ K

abbrev BurgersHLLFluxContractUnfolded : Prop :=
  ∀ {A : Type} [AddCommGroup A] (projection : A →+ ℝ) (model : Model ℝ A ℝ),
    (∀ a u, model.flux a u = projection a * Scalar.burgersFlux u) →
    ∀ lo hi, FluxSplits model (Set.Icc lo hi) (burgersHLL projection) (burgersHLLRate projection) 1

end CFDLean.Verification.BlocksBLKChallenge
