import CFDLean.Exec.FV.Contracts.Blocks.HO.DriverRefinement
import CFDLean.Exec.FV.Contracts.ReconstructedUpdate

/-! Exact-real invariant-domain statements for high-order reconstructed steps. -/

noncomputable section

namespace CFDLean.Verification.BlocksHOChallenge

open CFDLean CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.FV.Contracts.Blocks
open scoped BigOperators

-- Restated signatures retain names of hypotheses and implicit instances.
set_option linter.unusedVariables false

-- These helpers spell out the private expressions in the original statements.
private def directionalNeighbors {n : ℕ} (d : Fin 2) (cell : CFDLean.PeriodicMesh2D.Cell n) :
    CFDLean.PeriodicMesh2D.Cell n × CFDLean.PeriodicMesh2D.Cell n :=
  if d == 0 then ((cell.1, prevIdx cell.2), (cell.1, nextIdx cell.2))
  else ((prevIdx cell.1, cell.2), (nextIdx cell.1, cell.2))

private def lineScaleFactor (lo hi m : ℝ) (raw : Fin 3 → ℝ) : ℝ :=
  HighOrderSamples.scaleFactor lo hi m (min m (min (raw 0) (min (raw 1) (raw 2))))
    (max m (max (raw 0) (max (raw 1) (raw 2))))

private def rawExtrema (mean : ℝ) (x : Fin (2 * 3) → Fin 3 → ℝ) : ℝ × ℝ :=
  let points : Finset (Fin (2 * 3) × Fin 3) := Finset.univ
  let read (p : Fin (2 * 3) × Fin 3) := x p.1 p.2
  (min mean (points.inf' Finset.univ_nonempty read), max mean (points.sup' Finset.univ_nonempty read))

private abbrev records {n : ℕ} (h : 2 ≤ n) := Mesh2D.PeriodicMUSCL.realMesh h 0
private abbrev topology {n : ℕ} := Periodic2D.generatedTopology n (fun i => (i : ℝ)) 0
private abbrev quadratureExterior {S : Type} {n : ℕ} (h : 2 ≤ n) :
    ExteriorTrace ℝ (cartesianHoMesh h) S :=
  fun _ _ tag _ => Fin.elim0 tag


abbrev SumExternalOccurrences : Prop :=
  ∀ {m : Mesh ℝ} {rule : FaceQuadrature m} {Y : Type}
    [AddCommMonoid Y] (cell : m.Cell)
    (value : (k : Contribution m) → Fin (rule.count k.face) → Y),
    ∑ e : ExternalOccurrence rule cell, value e.1.val e.2 = ∑ k ∈ contrib m cell, ∑ j, value k j

abbrev SubcellAverageMem : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {I : Type} [Fintype I] {K : Set S},
    Convex ℝ K →
      ∀ (weight : I → ℝ) (updated : I → S),
        (∀ (i : I), 0 ≤ weight i) → ∑ i, weight i = 1 → (∀ (i : I), updated i ∈ K) → ∑ i, weight i • updated i ∈ K

abbrev SubcellUpdateAverage : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {I : Type} [Fintype I] (weight : I → ℝ)
    (sample residual : I → S) (dt volume : ℝ),
    0 < volume →
      (∀ (i : I), weight i = 0 → residual i = 0) →
        ∑ i, weight i • (sample i - (dt / (weight i * volume)) • residual i) =
          ∑ i, weight i • sample i - (dt / volume) • ∑ i, residual i

abbrev SubcellResidualSum : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
    {rule : FaceQuadrature m}
    {samples : ReconstructionSamples rule S}
    (partition : SubcellPartition samples) (traces : rule.Traces)
    (exterior : ExteriorTrace (ℝ × ℕ) m S) (flux : NumericalTransfer m.Area S) (time : ℝ)
    (cell : m.Cell),
    ∑ j, partition.residual cell traces exterior flux time j =
      ∑ k ∈ contrib m cell,
        k.orient (reconstructedTransfer rule traces exterior flux time k.face)

abbrev SubcellResidualZero : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
    {rule : FaceQuadrature m}
    {samples : ReconstructionSamples rule S} [AddCommGroup m.Area]
    (partition : SubcellPartition samples),
    SubcellPartitionContract partition →
      ∀ (traces : rule.Traces) (exterior : ExteriorTrace (ℝ × ℕ) m S)
        (flux : NumericalTransfer m.Area S) (time : ℝ) (cell : m.Cell) (j : Fin (samples.count cell)),
        samples.weight cell j = 0 → partition.residual cell traces exterior flux time j = 0

abbrev SubcellCentralCancel : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
    {rule : FaceQuadrature m}
    {samples : ReconstructionSamples rule S} [AddCommGroup m.Area] {K : Set S}
    (model : Model ℝ m.Area S),
    ModelContract model K →
      ∀ (partition : SubcellPartition samples),
        SubcellPartitionContract partition →
          ∀ (cell : m.Cell) (j : Fin (samples.count cell)),
            0 < samples.weight cell j →
              (∑ e,
                  if partition.sample cell e = j then
                    partition.multiplier cell e •
                      partition.orient cell e (model.flux (partition.area cell e) (samples.value cell j))
                  else 0) =
                0

abbrev SubcellFluxMem : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
    {rule : FaceQuadrature m}
    {samples : ReconstructionSamples rule S} {K : Set S}
    {u : CellField m S} {time : ℝ} {traces : rule.Traces}
    {exterior : ExteriorTrace (ℝ × ℕ) m S}
    (partition : SubcellPartition samples) (cell : m.Cell)
    {model : Model ℝ m.Area S} {flux : NumericalTransfer m.Area S}
    {rate : m.Area → S → S → ℝ} {central : ℝ} [AddCommGroup m.Area],
    ModelContract model K →
      FluxContract model K flux rate central →
        SubcellPartitionContract partition →
          ReconstructionContract samples traces exterior K time u →
            BoundaryContract exterior K →
              ∀ (dt : ℝ),
                0 ≤ dt →
                  0 < m.measure cell →
                    ∀ (j : Fin (samples.count cell)),
                      0 < samples.weight cell j →
                        dt * partition.rateSum cell traces exterior rate time j ≤ samples.weight cell j * m.measure cell →
                          samples.value cell j -
                              (dt / (samples.weight cell j * m.measure cell)) •
                                partition.residual cell traces exterior flux time j ∈
                            K

abbrev ReconstructedFeMem : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
    {rule : FaceQuadrature m}
    {samples : ReconstructionSamples rule S} {K : Set S}
    {u : CellField m S} {time : ℝ} {traces : rule.Traces}
    {exterior : ExteriorTrace (ℝ × ℕ) m S} {model : Model ℝ m.Area S}
    {flux : NumericalTransfer m.Area S} {rate : m.Area → S → S → ℝ} {central : ℝ}
    [AddCommGroup m.Area] (cells : CellIndex m),
    ModelContract model K →
      FluxContract model K flux rate central →
        MeshContract m →
          BoundaryContract exterior K →
            ∀ (partition : SubcellPartition samples),
              SubcellPartitionContract partition →
                ReconstructionContract samples traces exterior K time u →
                  ∀ (dt : ℝ),
                    0 ≤ dt →
                      ReconstructedCFL partition traces exterior rate time dt →
                        ∀ (cell : m.Cell),
                          reconstructedStep model cells rule traces exterior flux time dt
                              u cell ∈
                            K

abbrev AdvanceReconstructedMem : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {n : ℕ} (width : Fin n → ℝ)
    (model : Model ℝ ℝ S) (coordinates : Components ℝ S)
    (reconstruct : ScalarReconstruction (Periodic1D.mesh width 1))
    (stencil : Fin n → Array (Fin n)) (flux : NumericalTransfer ℝ S) (time dt : ℝ) (u : Fin n → S)
    (c : Fin n),
    Contracts.RealStateOps model →
      ∀ {K : Set S},
        Convex ℝ K →
          (have t := Contracts.reconstructedTrace width model coordinates reconstruct stencil u;
            (1 / 2 : ℝ) • (t (c, false) + t (c, true)) = u c) →
            (have t := Contracts.reconstructedTrace width model coordinates reconstruct stencil u;
              Contracts.localUpdate (flux 1) (2 * dt / width c) (t (prevIdx c, true))
                  (t (c, false)) (t (c, true)) ∈
                K) →
              (have t := Contracts.reconstructedTrace width model coordinates reconstruct stencil u;
                Contracts.localUpdate (flux 1) (2 * dt / width c) (t (c, false)) (t (c, true))
                    (t (nextIdx c, false)) ∈
                  K) →
                (Periodic1D.advancePeriodic width 1 model coordinates reconstruct stencil flux time dt
                        u).get
                    c ∈
                  K

abbrev ReconstructedRunMem : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
    {rule : FaceQuadrature m} (model : Model ℝ m.Area S)
    (cells : CellIndex m) (flux : NumericalTransfer m.Area S)
    (exterior : ExteriorTrace (ℝ × ℕ) m S)
    (reconstruct : ℝ → CellField m S → ReconstructionStage rule)
    [AddCommGroup m.Area] {K : Set S} {rate : m.Area → S → S → ℝ} {central : ℝ},
    ModelContract model K →
      FluxContract model K flux rate central →
        MeshContract m →
          BoundaryContract exterior K →
            ∀ (tab : ShuOsherTableau ℝ),
              TimeContract tab →
                ∀ (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (initial : CellField m S),
                  (∀ (cell : m.Cell), initial cell ∈ K) →
                    ReconstructedStageSafety model cells flux exterior reconstruct K rate
                        tab stageTime time dt initial →
                      ∀ (cell : m.Cell),
                        reconstructedRun model cells flux exterior reconstruct tab
                            stageTime time dt initial cell ∈
                          K

abbrev LimitedMidpointsMem : Prop :=
  ∀ (limiter : Limiter),
    limiter ≠ Limiter.none →
      ∀ (l u r : ℝ),
        have half := limiterSlope limiter (u - l) (r - u) / 2;
        u - half ∈ Set.Icc (min l u) (max l u) ∧ u + half ∈ Set.Icc (min u r) (max u r)

abbrev UniformMusclMidpoints : Prop :=
  ∀ {n : ℕ} (width : ℝ),
    0 < width →
      ∀ (limiter : Limiter) (u : Fin n → ℝ) (cell : Fin n) (side : Bool),
        have half :=
          limiterSlope limiter (u cell - u (prevIdx cell))
              (u (nextIdx cell) - u cell) /
            2;
        Periodic1D.muscl (width := fun _ : Fin n => width) (unitArea := 1)
          (limiterSlope limiter) u cell (cell, side) =
          if side = true then u cell + half else u cell - half

abbrev UniformMusclMean : Prop :=
  ∀ {n : ℕ} (width : ℝ),
    0 < width →
      ∀ (limiter : Limiter) (u : Fin n → ℝ) (cell : Fin n),
        have trace := Periodic1D.muscl (width := fun _ : Fin n => width) (unitArea := 1)
          (limiterSlope limiter) u cell;
        (trace (cell, false) + trace (cell, true)) / 2 = u cell

abbrev UniformMusclTraceMem : Prop :=
  ∀ {n : ℕ} (width : ℝ),
    0 < width →
      ∀ (limiter : Limiter),
        limiter ≠ Limiter.none →
          ∀ (u : Fin n → ℝ) {lo hi : ℝ},
            (∀ (c : Fin n), u c ∈ Set.Icc lo hi) →
              ∀ (cell : Fin n) (side : Bool),
                Periodic1D.muscl (width := fun _ : Fin n => width) (unitArea := 1)
          (limiterSlope limiter) u cell (cell, side) ∈ Set.Icc lo hi

abbrev DirectionalMusclMidpoints : Prop :=
  ∀ {n : ℕ} (g : Mesh2D.PeriodicMUSCL.Grid ℝ n)
    (t : Indexed2D.Topology ℝ (n * n) (2 * (n * n)) 0) (limiter : Limiter)
    (u : Fin (n * n) → ℝ) (cell : CFDLean.PeriodicMesh2D.Cell n) (face : CFDLean.PeriodicMesh2D.Face n) (side : Bool),
    have center := u ((CFDLean.PeriodicMesh2D.cellIndex n) cell);
    have adjacent := directionalNeighbors face.1 cell;
    have half :=
      limiterSlope limiter (center - u ((CFDLean.PeriodicMesh2D.cellIndex n) adjacent.1))
          (u ((CFDLean.PeriodicMesh2D.cellIndex n) adjacent.2) - center) /
        2;
    Reconstruction2D.directional g t limiter u ((CFDLean.PeriodicMesh2D.cellIndex n) cell)
        (Sum.inl ((CFDLean.PeriodicMesh2D.faceIndex n) face, side)) =
      if side = true then center - half else center + half

abbrev DirectionalMusclMean : Prop :=
  ∀ {n : ℕ} (g : Mesh2D.PeriodicMUSCL.Grid ℝ n)
    (t : Indexed2D.Topology ℝ (n * n) (2 * (n * n)) 0) (limiter : Limiter)
    (u : Fin (n * n) → ℝ) (d : Fin 2) (cell : CFDLean.PeriodicMesh2D.Cell n),
    have trace := Reconstruction2D.directional g t limiter u ((CFDLean.PeriodicMesh2D.cellIndex n) cell);
    (trace (Sum.inl ((CFDLean.PeriodicMesh2D.faceIndex n) (d, cell), false)) +
          trace
            (Sum.inl
              ((CFDLean.PeriodicMesh2D.faceIndex n) (d, (Equiv.symm (CFDLean.PeriodicMesh2D.neighbor d)) cell), true))) /
        2 =
      u ((CFDLean.PeriodicMesh2D.cellIndex n) cell)

abbrev DirectionalMusclTraceMem : Prop :=
  ∀ {n : ℕ} (g : Mesh2D.PeriodicMUSCL.Grid ℝ n)
    (t : Indexed2D.Topology ℝ (n * n) (2 * (n * n)) 0) (limiter : Limiter),
    limiter ≠ Limiter.none →
      ∀ (u : Fin (n * n) → ℝ) {lo hi : ℝ},
        (∀ (c : Fin (n * n)), u c ∈ Set.Icc lo hi) →
          ∀ (cell : CFDLean.PeriodicMesh2D.Cell n) (face : CFDLean.PeriodicMesh2D.Face n) (side : Bool),
            Reconstruction2D.directional g t limiter u ((CFDLean.PeriodicMesh2D.cellIndex n) cell)
                (Sum.inl ((CFDLean.PeriodicMesh2D.faceIndex n) face, side)) ∈
              Set.Icc lo hi

abbrev CartesianBarthJespersenTraceBounds : Prop :=
  ∀ {n : ℕ} (h : 2 ≤ n) (u : Mesh2D.Values ℝ (n * n)) (face : CFDLean.PeriodicMesh2D.Face n),
    have data := Mesh2D.PeriodicMUSCL.read u;
    have inc := CFDLean.PeriodicScalarMUSCL.incidences 0;
    have sides := (CFDLean.PeriodicMesh2D.geometry h 0).interfaces;
    cartesianBJPairs h u face ∈
      Set.Icc
        (CFDLean.ScalarMUSCL.stencilMin data inc (sides.tail face),
          CFDLean.ScalarMUSCL.stencilMin data inc (sides.head face))
        (CFDLean.ScalarMUSCL.stencilMax data inc (sides.tail face),
          CFDLean.ScalarMUSCL.stencilMax data inc (sides.head face))

abbrev CartesianBarthJespersenMean : Prop :=
  ∀ {n : ℕ} (h : 2 ≤ n) (u : Mesh2D.Values ℝ (n * n)) (d : Fin 2) (k : CFDLean.PeriodicMesh2D.Cell n),
    ((cartesianBJPairs h u (d, k)).1 +
          (cartesianBJPairs h u
              (d, (Equiv.symm (CFDLean.PeriodicMesh2D.neighbor d)) k)).2) /
        2 =
      u[(CFDLean.PeriodicMesh2D.cellIndex n) k]

abbrev ReconstructedTransferPoint : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
    (traces : m.Incidence → S) (exterior : ExteriorTrace ℝ m S)
    (flux : NumericalTransfer m.Area S) (time : ℝ) (face : m.Face),
    reconstructedTransfer (pointQuadrature m)
        (fun x x_1 => traces) (timeOnlyExterior exterior) flux time face =
      transfers flux exterior time traces face

abbrev ChainReconstructionContract : Prop :=
  ∀ {m : Mesh ℝ} {rule : FaceQuadrature m} {S : Type}
    [AddCommGroup S] [Module ℝ S] (lines : BoundaryLines rule)
    (nodes : ChainNodes) (point : m.Cell → Fin lines.count → Fin nodes.count → S)
    (lineWeight : m.Cell → Fin lines.count → ℝ) (traces : rule.Traces)
    (exterior : ExteriorTrace (ℝ × ℕ) m S) (K : Set S) (time : ℝ) (u : CellField m S),
    (∀ (c : m.Cell) (l : Fin lines.count), 0 < lineWeight c l) →
      (∀ (f : m.Face), 0 < rule.count f) →
        (∀ (f : m.Face) (j : Fin (rule.count f)), 0 ≤ rule.multiplier f j) →
          (∀ (c : m.Cell), ∑ l, lineWeight c l = 1) →
            (∀ (c : m.Cell), ∑ l, lineWeight c l • ∑ j, nodes.localWeight j • point c l j = u c) →
              (∀ (c : m.Cell) (l : Fin lines.count) (j : Fin nodes.count), point c l j ∈ K) →
                (∀ (c : m.Cell) (e : ExternalOccurrence rule c),
                    match (lines.identify c) e with
                    | (l, incoming) =>
                      have pair := rule.pair traces exterior time e.1.val.face e.snd;
                      point c l (nodes.boundary incoming) = if incoming = true then pair.2 else pair.1) →
                  ReconstructionContract
                    (chainSamples lines nodes point lineWeight) traces exterior K time u

abbrev ChainPartitionContract : Prop :=
  ∀ {m : Mesh ℝ} {rule : FaceQuadrature m} {S : Type}
    (lines : BoundaryLines rule) (nodes : ChainNodes)
    (point : m.Cell → Fin lines.count → Fin nodes.count → S) (lineWeight : m.Cell → Fin lines.count → ℝ)
    [AddCommGroup m.Area],
    (∀ (c : m.Cell) (l : Fin lines.count), 0 < lineWeight c l) →
      SubcellPartitionContract
        (chainPartition lines nodes point lineWeight)

abbrev PeriodicChainPartition : Prop :=
  ∀ {n : ℕ} (width : Fin n → ℝ) {S : Type} (nodes : ChainNodes)
    (traces : Fin n × Bool → S) (point : Fin n → Fin nodes.count → S),
    SubcellPartitionContract
      (periodicChainStage width nodes traces point).partition

abbrev PeriodicChainReconstruction : Prop :=
  ∀ {n : ℕ} (width : Fin n → ℝ) {S : Type} [AddCommGroup S] [Module ℝ S]
    (nodes : ChainNodes) (traces : Fin n × Bool → S)
    (point : Fin n → Fin nodes.count → S) (K : Set S) (time : ℝ) (u : Fin n → S),
    (∀ (c : Fin n), ∑ j, nodes.localWeight j • point c j = u c) →
      (∀ (c : Fin n) (j : Fin nodes.count), point c j ∈ K) →
        (∀ (c : Fin n) (side : Bool), point c (nodes.boundary side) = traces (c, !side)) →
          ReconstructionContract
            (periodicChainStage width nodes traces point).samples
            (periodicChainStage width nodes traces point).traces
            (periodicChainExterior width) K time u

abbrev CartesianChainPartition : Prop :=
  ∀ {n : ℕ} (h : 2 ≤ n) {S : Type} {q : ℕ} (weight : Fin q → ℝ) (nonneg : ∀ (j : Fin q), 0 ≤ weight j)
    (nodes : ChainNodes) (point : Fin (n * n) → Fin (2 * q) → Fin nodes.count → S),
    (∀ (j : Fin q), 0 < weight j) →
      SubcellPartitionContract
        (cartesianChainStage h weight nonneg nodes point).partition

abbrev CartesianChainReconstruction : Prop :=
  ∀ {n : ℕ} (h : 2 ≤ n) {S : Type} [AddCommGroup S] [Module ℝ S] {q : ℕ} (weight : Fin q → ℝ)
    (nonneg : ∀ (j : Fin q), 0 ≤ weight j) (nodes : ChainNodes)
    (point : Fin (n * n) → Fin (2 * q) → Fin nodes.count → S) (K : Set S) (time : ℝ) (u : Fin (n * n) → S),
    0 < q →
      (∀ (j : Fin q), 0 < weight j) →
        ∑ j, weight j = 1 →
          (∀ (c : Fin (n * n)),
              ∑ l, (weight (finProdFinEquiv.symm l).2 / 2) • ∑ j, nodes.localWeight j • point c l j = u c) →
            (∀ (c : Fin (n * n)) (l : Fin (2 * q)) (j : Fin nodes.count), point c l j ∈ K) →
              ReconstructionContract
                (cartesianChainStage h weight nonneg nodes point).samples
                (cartesianChainStage h weight nonneg nodes point).traces
                (cartesianChainExterior h) K time u

abbrev UnlimitedMusclTraceOutside : Prop :=
  Periodic1D.muscl (width := fun _ : Fin 3 => (1 : ℝ)) (unitArea := 1)
      (limiterSlope Limiter.none)
      (fun j => if ↑j = 2 then 1 else 0) 1 (1, false) ∉
    Set.Icc 0 1

abbrev RawLineTracesEqLift : Prop :=
  ∀ {n : ℕ} {S : Type} (dx : ℝ) (coordinates : Components ℝ S) (model : Model ℝ ℝ S)
    (reconstruct : ScalarReconstruction (Periodic1D.mesh (fun _ : Fin n => dx) 1)) (u : Fin n → S)
    (side : Fin n × Bool),
    rawLineTraces dx coordinates reconstruct u side =
      lift
        { zero := model.zero, add := model.add, sub := model.sub, scale := model.scale, flux := model.flux,
          speed := model.speed, admissible := model.admissible, testAdmissible := fun x => true }
        coordinates reconstruct (fun i => #[i]) (Periodic1D.cellIndex (fun x => dx) 1)
        (Periodic1D.incidenceIndex (fun x => dx) 1) u side

abbrev ScalarMusclPeriodicContract : Prop :=
  ∀ {n : ℕ} (dx : ℝ),
    0 < dx →
      ∀ (limiter : Limiter),
        limiter ≠ Limiter.none →
          ∀ (u : Fin n → ℝ) {lo hi : ℝ},
            (∀ (c : Fin n), u c ∈ Set.Icc lo hi) →
              ∀ (time : ℝ),
                have raw :=
                  rawLineTraces dx (scalarComponents ℝ)
                    (Periodic1D.muscl (limiterSlope limiter)) u;
                have stage :=
                  periodicChainStage (fun x => dx)
                    ChainNodes.endpoints raw
                    (fun cell point => raw (cell, point.val == 1));
                ReconstructionContract stage.samples stage.traces
                    (periodicChainExterior fun x => dx) (Set.Icc lo hi) time u ∧
                  SubcellPartitionContract stage.partition

abbrev ScalarMusclCartesianContract : Prop :=
  ∀ {n : ℕ} (h : 2 ≤ n) (limiter : Limiter),
    limiter ≠ Limiter.none →
      ∀ (u : Fin (n * n) → ℝ) {lo hi : ℝ},
        (∀ (c : Fin (n * n)), u c ∈ Set.Icc lo hi) →
          ∀ (time : ℝ),
            have stage :=
              cartesianMidpointStage h
                (directionalCartesianTrace h limiter u);
            ReconstructionContract stage.samples stage.traces
                (cartesianChainExterior h) (Set.Icc lo hi) time u ∧
              SubcellPartitionContract stage.partition

abbrev ScalarBarthJespersenCartesianContract : Prop :=
  ∀ {n : ℕ} (h : 2 ≤ n) (u : Mesh2D.Values ℝ (n * n)) {lo hi : ℝ},
    (∀ (c : Fin (n * n)), u[c] ∈ Set.Icc lo hi) →
      ∀ (time : ℝ),
        have stage :=
          cartesianMidpointStage h
            (barthJespersenCartesianTrace h u);
        ReconstructionContract stage.samples stage.traces
            (cartesianChainExterior h) (Set.Icc lo hi) time (_root_.Vector.get u) ∧
          SubcellPartitionContract stage.partition

abbrev CartesianLinearPairMean : Prop :=
  ∀ {n : ℕ} (h : 2 ≤ n) (mode : Mesh2D.PeriodicMUSCL.Mode) (u : Mesh2D.Values ℝ (n * n))
    (d : Fin 2) (k : CFDLean.PeriodicMesh2D.Cell n),
    ((cartesianLinearPairs h mode u (d, k)).1 +
          (cartesianLinearPairs h mode u
              (d, (Equiv.symm (CFDLean.PeriodicMesh2D.neighbor d)) k)).2) /
        2 =
      u[(CFDLean.PeriodicMesh2D.cellIndex n) k]

abbrev ScalarCartesianMidpointContract : Prop :=
  ∀ {n : ℕ} (h : 2 ≤ n) (trace : Fin (n * n) → Fin 2 → Bool → ℝ) (u : Fin (n * n) → ℝ) {lo hi : ℝ} (time : ℝ),
    (∀ (c : Fin (n * n)) (d : Fin 2), (trace c d false + trace c d true) / 2 = u c) →
      (∀ (c : Fin (n * n)) (d : Fin 2) (side : Bool), trace c d side ∈ Set.Icc lo hi) →
        have stage := cartesianMidpointStage h trace;
        ReconstructionContract stage.samples stage.traces
            (cartesianChainExterior h) (Set.Icc lo hi) time u ∧
          SubcellPartitionContract stage.partition

abbrev LobattoMean : Prop :=
  ∀ (m l r : ℝ), l / 6 + 2 / 3 * HighOrderSamples.lobattoMiddle m l r + r / 6 = m

abbrev TransverseQuadratureMean : Prop :=
  ∀ (m : ℝ) (p : CartesianWeno.Polynomial ℝ),
    ∑ j : Fin 3,
        gaussLegendre3[j].2 *
          CartesianWeno.evaluate m p gaussLegendre3[j].1 =
      m

abbrev TransverseLineMeansMean : Prop :=
  ∀ {S : Type} {n : ℕ} (coordinates : Components ℝ S) (epsilon : ℝ)
    (u : Mesh2D.Values S (n * n)) (normalX : Bool) (cell : Fin (n * n)) (k : Fin coordinates.count),
    (∀ (values : Fin coordinates.count → ℝ), coordinates.unpack (coordinates.pack values) k = values k) →
      have lines :=
        CartesianWeno.lineMeans coordinates epsilon gaussLegendre3 u
          normalX cell;
      ∑ q : Fin 3, gaussLegendre3[q].2 * coordinates.unpack lines[q] k =
        coordinates.unpack u[cell] k

abbrev CartesianLobattoMean : Prop :=
  ∀ {S : Type} {n : ℕ} (coordinates : Components ℝ S) (epsilon : ℝ)
    (u : Mesh2D.Values S (n * n)) (cell : Fin (n * n)) (left right : Bool → Fin 3 → S)
    (k : Fin coordinates.count),
    (∀ (values : Fin coordinates.count → ℝ), coordinates.unpack (coordinates.pack values) k = values k) →
      have line := fun normalX q =>
        coordinates.unpack
          (CartesianWeno.lineMeans coordinates epsilon gaussLegendre3 u
              normalX cell)[q]
          k;
      ∑ d,
          ∑ q,
            gaussLegendre3[q].2 / 2 *
              (coordinates.unpack (left d q) k / 6 +
                  2 / 3 *
                    HighOrderSamples.lobattoMiddle (line d q) (coordinates.unpack (left d q) k)
                      (coordinates.unpack (right d q) k) +
                coordinates.unpack (right d q) k / 6) =
        coordinates.unpack u[cell] k

abbrev ScaleFactorEqMin : Prop :=
  ∀ (lo hi m low high : ℝ),
    lo ≤ m →
      m ≤ hi →
        HighOrderSamples.scaleFactor lo hi m low high =
          min 1 (min (if hi < high then (hi - m) / (high - m) else 1) (if low < lo then (m - lo) / (m - low) else 1))

abbrev ScaledSampleMem : Prop :=
  ∀ (lo hi m low high x : ℝ),
    lo ≤ m →
      m ≤ hi →
        low ≤ x →
          x ≤ high →
            HighOrderSamples.scaleSample m (HighOrderSamples.scaleFactor lo hi m low high)
                x ∈
              Set.Icc lo hi

abbrev ScaledSamplesMean : Prop :=
  ∀ {I : Type} [Fintype I] (w x : I → ℝ) (m θ : ℝ),
    ∑ i, w i = 1 → ∑ i, w i * x i = m → ∑ i, w i * HighOrderSamples.scaleSample m θ (x i) = m

abbrev ReconstructedTransferGauss : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
    (traces : m.Face → Fin 3 → m.Incidence → S) (exterior : ExteriorTrace ℝ m S)
    (flux : NumericalTransfer m.Area S) (time : ℝ) (face : m.Face),
    let rule : FaceQuadrature m := { count := fun x => 3, multiplier := fun x q => gaussLegendre3[q].2 };
    have pair := fun q => facePair exterior time (traces face q) face;
    have left := _root_.Vector.ofFn fun q => (pair q).1;
    have right := _root_.Vector.ofFn fun q => (pair q).2;
    ∑ q : Fin 3, rule.multiplier face q • flux (m.area face) left[q] right[q] =
      reconstructedTransfer rule traces
        (timeOnlyExterior exterior) flux time face

abbrev CartesianIntegrateEqSum : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S]
    (model : Model ℝ (Mesh2D.Area ℝ) S),
    StateOps model →
      ∀ (flux : NumericalTransfer (Mesh2D.Area ℝ) S) (area : Mesh2D.Area ℝ)
        (q : CartesianWeno.Quadrature ℝ) (l r : _root_.Vector S 3),
        CartesianWeno.integrate model flux q area l r = ∑ j : Fin 3, q[j].2 • flux area l[j] r[j]

abbrev ScalarWenoPeriodicContract : Prop :=
  ∀ {n : ℕ} (dx epsilon : ℝ) (u : Fin n → ℝ) {lo hi : ℝ},
    (∀ (c : Fin n), u c ∈ Set.Icc lo hi) →
      ∀ (time : ℝ),
        have raw :=
          rawLineTraces dx (scalarComponents ℝ)
            (Periodic1D.wenoJS5 epsilon) u;
        have points := lineLobattoPoint (scalarComponents ℝ) u raw;
        have factor := fun c => lineScaleFactor lo hi (u c) (points c);
        have selected := fun side => HighOrderSamples.scaleSample (u side.1) (factor side.1) (raw side);
        have stage :=
          periodicChainStage (fun x => dx)
            ChainNodes.lobatto selected fun c j =>
            HighOrderSamples.scaleSample (u c) (factor c) (points c j);
        ReconstructionContract stage.samples stage.traces
            (periodicChainExterior fun x => dx) (Set.Icc lo hi) time u ∧
          SubcellPartitionContract stage.partition

abbrev CartesianWenoPointComponentMean : Prop :=
  ∀ {n : ℕ} (h : 2 ≤ n) {S : Type} (coordinates : Components ℝ S) (epsilon : ℝ)
    (u : Mesh2D.Values S (n * n)) (cell : Fin (n * n)) (k : Fin coordinates.count),
    (∀ (values : Fin coordinates.count → ℝ), coordinates.unpack (coordinates.pack values) k = values k) →
      ∑ l,
          cartesianWenoWeight (finProdFinEquiv.symm l).2 / 2 *
            ∑ j,
              ChainNodes.lobatto.localWeight j *
                coordinates.unpack (cartesianWenoPoint h coordinates epsilon u cell l j)
                  k =
        coordinates.unpack u[cell] k

-- The scalar and Euler Cartesian WENO statements use the fixed quadrature weight
-- nonnegativity proof as a constructor argument. That argument is proof-irrelevant.
abbrev ScalarWenoCartesianContract : Prop :=
  ∀ {n : ℕ} (h : 2 ≤ n) (epsilon : ℝ) (u : Mesh2D.Values ℝ (n * n)) {lo hi : ℝ},
    (∀ (c : Fin (n * n)), u[c] ∈ Set.Icc lo hi) →
      ∀ (time : ℝ),
        have point :=
          cartesianWenoPoint h (scalarComponents ℝ) epsilon u;
        have factor := fun c =>
          have extremes := rawExtrema u[c] (point c);
          HighOrderSamples.scaleFactor lo hi u[c] extremes.1 extremes.2;
        have actual := fun c l j => HighOrderSamples.scaleSample u[c] (factor c) (point c l j);
        have stage :=
          cartesianChainStage h cartesianWenoWeight (fun j => (cartesianWenoWeight_pos j).le)
            ChainNodes.lobatto actual;
        ReconstructionContract stage.samples stage.traces
            (cartesianChainExterior h) (Set.Icc lo hi) time (_root_.Vector.get u) ∧
          SubcellPartitionContract stage.partition

abbrev LineMeansComponent : Prop :=
  ∀ {α S : Type} {n : ℕ} [Scalar α] [(k : ℕ) → OfNat α k]
    (coordinates : Components α S) (epsilon : α) (quadrature : CartesianWeno.Quadrature α)
    (u : Mesh2D.Values S (n * n)) (normalX : Bool) (cell : Fin (n * n)) (q : Fin 3)
    (k : Fin coordinates.count),
    (∀ (values : Fin coordinates.count → α), coordinates.unpack (coordinates.pack values) k = values k) →
      coordinates.unpack (CartesianWeno.lineMeans coordinates epsilon quadrature u normalX cell)[q] k =
        CartesianWeno.evaluate (coordinates.unpack u[cell] k)
          (CartesianWeno.linePolynomial epsilon (fun i => coordinates.unpack u[i] k) normalX cell)
          quadrature[q].1

abbrev EulerLineStrictDomain : Prop :=
  ∀ (γ : ℝ) (u : CFDLean.Vector 3),
    u ∈ eulerLineDomain γ ↔ Instances.eulerAdmissible γ u

abbrev EulerLineModelContract : Prop :=
  ∀ (γ : ℝ),
    1 < γ →
      ModelContract (Contracts.eulerModel γ)
        (eulerLineDomain γ)

abbrev EulerLineFluxContract : Prop :=
  ∀ (γ : ℝ),
    1 < γ →
      FluxContract (Contracts.eulerModel γ)
        (eulerLineDomain γ)
        (rusanov (Contracts.eulerModel γ) (1 / 2))
        (fun a l r => (Contracts.eulerModel γ).speed a l r / 2) (1 / 2)

abbrev EulerLineLobattoMean : Prop :=
  ∀ {n : ℕ} (u : Fin n → CFDLean.Vector 3) (raw : Fin n × Bool → CFDLean.Vector 3) (cell : Fin n),
    ∑ j,
        ChainNodes.lobatto.localWeight j •
          lineLobattoPoint (conservedComponents ℝ 3) u raw cell j =
      u cell

abbrev EulerLineReconstructedRunMem : Prop :=
  ∀ {n : ℕ} (γ dx : ℝ),
    1 < γ →
      0 < dx →
        ∀
          (reconstruct :
            ℝ →
              (Fin n → CFDLean.Vector 3) →
                ReconstructionStage
                  (pointQuadrature (Periodic1D.mesh (fun x => dx) 1)))
          (tab : ShuOsherTableau ℝ),
          TimeContract tab →
            ∀ (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (u : Fin n → CFDLean.Vector 3),
              (∀ (c : Fin n), u c ∈ eulerLineDomain γ) →
                ReconstructedStageSafety (Contracts.eulerModel γ)
                    (Periodic1D.cellIndex (fun x => dx) 1)
                    (rusanov (Contracts.eulerModel γ) (1 / 2))
                    (periodicChainExterior fun x => dx) reconstruct
                    (eulerLineDomain γ)
                    (fun a l r => (Contracts.eulerModel γ).speed a l r / 2) tab stageTime time dt u →
                  ∀ (c : (Periodic1D.mesh (fun x => dx) 1).Cell),
                    reconstructedRun (Contracts.eulerModel γ)
                        (Periodic1D.cellIndex (fun x => dx) 1)
                        (rusanov (Contracts.eulerModel γ) (1 / 2))
                        (periodicChainExterior fun x => dx) reconstruct tab stageTime
                        time dt u c ∈
                      eulerLineDomain γ

abbrev EulerCartesianReconstructedRunMem : Prop :=
  ∀ {n q : ℕ} (h : 2 ≤ n) (γ : ℝ),
    1 < γ →
      ∀ (test : Mesh2D.Euler.State ℝ → Bool) (weight : Fin q → ℝ)
        (reconstruct :
          ℝ →
            (Fin (n * n) → Mesh2D.Euler.State ℝ) →
              ReconstructionStage
                (cartesianRule h weight))
        (tab : ShuOsherTableau ℝ),
        TimeContract tab →
          ∀ (stageTime : ℝ → ℝ → ℝ → ℝ) (time dt : ℝ) (u : Fin (n * n) → Mesh2D.Euler.State ℝ),
            (∀ (c : Fin (n * n)), u c ∈ euler2DDomain γ) →
              ReconstructedStageSafety
                  (euler2DModel γ test)
                  (Indexed2D.cellIndex (Mesh2D.PeriodicMUSCL.realMesh h 0)
                    (Periodic2D.generatedTopology n (fun i => ↑i) 0))
                  (euler2DTransfer γ test)
                  (cartesianChainExterior h) reconstruct
                  (euler2DDomain γ)
                  (euler2DSplitRate γ test) tab stageTime time dt u →
                ∀
                  (c :
                    (Indexed2D.mesh (Mesh2D.PeriodicMUSCL.realMesh h 0)
                        (Periodic2D.generatedTopology n (fun i => ↑i) 0)).Cell),
                  reconstructedRun (euler2DModel γ test)
                      (Indexed2D.cellIndex (Mesh2D.PeriodicMUSCL.realMesh h 0)
                        (Periodic2D.generatedTopology n (fun i => ↑i) 0))
                      (euler2DTransfer γ test)
                      (cartesianChainExterior h) reconstruct tab stageTime time dt u c ∈
                    euler2DDomain γ

abbrev EulerLineMusclContract : Prop :=
  ∀ {n : ℕ} (γ dx : ℝ),
    0 < dx →
      ∀ (limiter : Limiter) (u : Fin n → CFDLean.Vector 3) (time : ℝ),
        (∀ (c : Fin n) (side : Bool),
            rawLineTraces dx (conservedComponents ℝ 3)
                (Periodic1D.muscl (limiterSlope limiter)) u (c, side) ∈
              eulerLineDomain γ) →
          have stage := eulerLineMusclStage dx limiter u;
          ReconstructionContract stage.samples stage.traces
              (periodicChainExterior fun x => dx)
              (eulerLineDomain γ) time u ∧
            SubcellPartitionContract stage.partition

abbrev EulerLineWenoContract : Prop :=
  ∀ {n : ℕ} (γ dx epsilon : ℝ) (u : Fin n → CFDLean.Vector 3) (time : ℝ),
    (∀ (c : Fin n) (j : Fin ChainNodes.lobatto.count),
        lineLobattoPoint (conservedComponents ℝ 3) u
            (rawLineTraces dx (conservedComponents ℝ 3)
              (Periodic1D.wenoJS5 epsilon) u)
            c j ∈
          eulerLineDomain γ) →
      have stage := eulerLineWenoStage dx epsilon u;
      ReconstructionContract stage.samples stage.traces
          (periodicChainExterior fun x => dx)
          (eulerLineDomain γ) time u ∧
        SubcellPartitionContract stage.partition

abbrev EulerCartesianMusclContract : Prop :=
  ∀ {n : ℕ} (h : 2 ≤ n) (γ : ℝ) (mode : EulerCartesianMusclMode)
    (u : Mesh2D.Values (Mesh2D.Euler.State ℝ) (n * n)) (time : ℝ),
    (∀ (c : Fin (n * n)) (d : Fin 2) (side : Bool),
        eulerCartesianMusclTrace h mode u c d side ∈
          euler2DDomain γ) →
      have stage :=
        cartesianMidpointStage h
          (eulerCartesianMusclTrace h mode u);
      ReconstructionContract stage.samples stage.traces
          (cartesianChainExterior h) (euler2DDomain γ)
          time (_root_.Vector.get u) ∧
        SubcellPartitionContract stage.partition

abbrev EulerCartesianWenoContract : Prop :=
  ∀ {n : ℕ} (h : 2 ≤ n) (γ epsilon : ℝ) (u : Mesh2D.Values (Mesh2D.Euler.State ℝ) (n * n))
    (time : ℝ),
    (∀ (c : Fin (n * n)) (l : Fin (2 * 3)) (j : Fin ChainNodes.lobatto.count),
        cartesianWenoPoint h (conservedComponents ℝ 4) epsilon u c l j ∈
          euler2DDomain γ) →
      have stage :=
        cartesianChainStage h cartesianWenoWeight (fun j => (cartesianWenoWeight_pos j).le)
          ChainNodes.lobatto
          (cartesianWenoPoint h (conservedComponents ℝ 4) epsilon u);
      ReconstructionContract stage.samples stage.traces
          (cartesianChainExterior h) (euler2DDomain γ)
          time (_root_.Vector.get u) ∧
        SubcellPartitionContract stage.partition

abbrev ReconstructedCFLIffNormalized : Prop :=
  ∀ {S : Type} {m : Mesh ℝ} {quadrature : FaceQuadrature m}
    {samples : ReconstructionSamples quadrature S}
    (partition : SubcellPartition samples) (traces : quadrature.Traces)
    (exterior : ExteriorTrace (ℝ × ℕ) m S) (rate : m.Area → S → S → ℝ) (time dt : ℝ),
    (∀ (cell : m.Cell), 0 < m.measure cell) →
      (ReconstructedCFL partition traces exterior rate time dt ↔
        ∀ (cell : m.Cell) (j : Fin (samples.count cell)),
          0 < samples.weight cell j →
            dt * (partition.rateSum cell traces exterior rate time j / (samples.weight cell j * m.measure cell)) ≤ 1)

abbrev PointReconstructedStepEqDriver : Prop :=
  ∀ {S : Type} {m : Mesh ℝ} [AddCommGroup S] [Module ℝ S]
    (model : Model ℝ m.Area S) (cells : CellIndex m) (traces : m.Incidence → S)
    (exterior : ExteriorTrace ℝ m S) (flux : NumericalTransfer m.Area S) (time dt : ℝ)
    (u : CellField m S),
    reconstructedStep model cells (pointQuadrature m)
        (fun x x_1 => traces) (timeOnlyExterior exterior) flux time dt u =
      advanceFV model
        (fvOperator model 1 fun x x_1 =>
          scatter model cells (transfers flux exterior time traces))
        time dt u

abbrev CartesianReconstructedStepEqDriver : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {n : ℕ} (h : 2 ≤ n)
    (model : Model ℝ (Mesh2D.Area ℝ) S),
    StateOps model →
      ∀
        (traces :
          (cartesianRule h cartesianWenoWeight).Traces)
        (flux : NumericalTransfer (Mesh2D.Area ℝ) S) (time dt : ℝ)
        (u : Mesh2D.Values S (n * n)),
        have inside :=
          _root_.Vector.ofFn fun f =>
            have pairs := fun q =>
              facePair (quadratureExterior h) time
                (traces (Sum.inl f) q) (Sum.inl f);
            CartesianWeno.integrate model flux gaussLegendre3
              (records h).interior[f].area (_root_.Vector.ofFn fun q => (pairs q).1)
              (_root_.Vector.ofFn fun q => (pairs q).2);
        _root_.Vector.get
            (Fixed2D.advanceFromTransfers (records h)
              topology model 1 dt u inside (_root_.Vector.ofFn Fin.elim0)) =
          reconstructedStep model
            (Indexed2D.cellIndex (records h)
              topology)
            (cartesianRule h cartesianWenoWeight) traces
            (cartesianChainExterior h) flux time dt (_root_.Vector.get u)

abbrev EulerCartesianMusclTraceEqRawLift : Prop :=
  ∀ {N : ℕ} (h : 2 ≤ N) (γ : ℝ) (test : Mesh2D.Euler.State ℝ → Bool)
    (mode : EulerCartesianMusclMode)
    (u : Mesh2D.Values (Mesh2D.Euler.State ℝ) (N * N)) (face : CFDLean.PeriodicMesh2D.Face N)
    (side : Bool),
    have i := Sum.inl ((CFDLean.PeriodicMesh2D.faceIndex N) face, side);
    eulerCartesianMusclTrace h mode u
        ((cartesianHoMesh h).incidentCell i) face.1 side =
      lift
        (have source := euler2DModel γ test;
        { zero := source.zero, add := source.add, sub := source.sub, scale := source.scale, flux := source.flux,
          speed := source.speed, admissible := source.admissible, testAdmissible := fun x => true })
        (conservedComponents ℝ 4)
        (eulerCartesianMusclReconstruction h mode)
        (Reconstruction2D.stencilCells (Mesh2D.PeriodicMUSCL.realSeam h 0))
        (Indexed2D.cellIndex (records h)
          topology)
        (Indexed2D.incidenceIndex (records h)
          topology)
        (_root_.Vector.get u) i

abbrev CartesianMidpointReconstructedStepEqDriver : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module ℝ S] {n : ℕ} (h : 2 ≤ n)
    (model : Model ℝ (Mesh2D.Area ℝ) S)
    (traces : (cartesianHoMesh h).Incidence → S)
    (flux : NumericalTransfer (Mesh2D.Area ℝ) S) (time dt : ℝ)
    (u : Mesh2D.Values S (n * n)),
    have inside :=
      _root_.Vector.ofFn fun f =>
        transfers flux (quadratureExterior h) time traces (Sum.inl f);
    _root_.Vector.get
        (Fixed2D.advanceFromTransfers (records h)
          topology model 1 dt u inside (_root_.Vector.ofFn Fin.elim0)) =
      reconstructedStep model
        (Indexed2D.cellIndex (records h)
          topology)
        (cartesianRule h cartesianMidpointWeight)
        (fun x x_1 => traces) (cartesianChainExterior h) flux time dt (_root_.Vector.get u)

end CFDLean.Verification.BlocksHOChallenge
