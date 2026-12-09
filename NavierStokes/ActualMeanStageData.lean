module

public import NavierStokes.ActualMeanPhysicalData
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Lean.Meta.Tactic.NormCast
public import NavierStokes.LocalAngularDiagonal
public import NavierStokes.PhysicalStageSupport
open Real

@[expose] public section

/-!
# Angular stage data for the actual physical means

The scalar is the same physical mean evaluated on the positive radial
half-plane.  Radial symmetry of the actual auxiliary graph proves its
Cartesian angular representation.  Native annulus support gives a positive
inner radius and the common shrinking outer support.
-/

noncomputable section

namespace NavierStokes.ActualMeanStageData

open Set Function Filter ProblemStatement
open scoped Topology ContDiff


/-- The fixed positive radial half-plane, without changing any graph data. -/
noncomputable def radialSection (p : DirectAngularDiagonal.CylPoint) : SpaceTime :=
  (p.1, AxisymmetricResidual.pack p.2.1 0 p.2.2)

theorem radialSection_slow p :
    DirectAngularDiagonal.slowPoint (radialSection p) = DirectAngularDiagonal.slowOfCyl p := by
  simp [radialSection, DirectAngularDiagonal.slowPoint, DirectAngularDiagonal.slowOfCyl]

section Generic

variable {h degree : ℝ} {N Δ : ℕ} {U : Set PhysicalGraphBounds.Plane}

noncomputable def coefficient (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ U ℝ) : DirectAngularDiagonal.Coefficient :=
  D.field ∘ radialSection

/-- This is a global identity, including the totalized angular frame at the axis. -/
theorem coefficient_angularField (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ U ℝ) :
    DirectAngularDiagonal.angularField (coefficient D) = D.angularField := by
  funext w
  rw [DirectAngularDiagonal.angularField, (fun D w ↦ show coefficient D (DirectAngularDiagonal.cylPoint w) = D.field w by
      change D.physical (PhysicalMeanJetBounds.physicalPoint h (radialSection (DirectAngularDiagonal.cylPoint w))) =
        D.physical (PhysicalMeanJetBounds.physicalPoint h w)
      rw [(fun h w ↦ show PhysicalMeanJetBounds.physicalPoint h (radialSection (DirectAngularDiagonal.cylPoint w)) = PhysicalMeanJetBounds.physicalPoint h w by
          have hs : (DirectAngularDiagonal.radius w) ^ 2 = (w.2 0) ^ 2 + (w.2 1) ^ 2 := sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
          simp [PhysicalMeanJetBounds.physicalPoint, radialSection, DirectAngularDiagonal.cylPoint,
            PhysicalGraphBounds.radialProjection_apply, AxisymmetricResidual.pack_zero,
            AxisymmetricResidual.pack_one, AxisymmetricResidual.pack_two]
          simp [PhysicalClassBounds.cartesianRadius, PhysicalGraphBounds.radialProfile,
            PhysicalGraphBounds.radiusPower, hs])])]
  change _ = D.field w • PhysicalMeanJetBounds.angularVector (PhysicalGraphBounds.radialProjection w)
  simp [PhysicalMeanJetBounds.angularVector, PhysicalGraphBounds.radialProjection_apply,
    DirectAngularDiagonal.radius, PolarCharts.radius, PhysicalClassBounds.cartesianRadius,
    smul_add, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- A conservative inner radius common to every native band and stage. -/
noncomputable def innerRadius (h a : ℝ) (s : DirectAngularDiagonal.Slow) : ℝ :=
  (a / 4) * sqrt (LocalAngularDiagonal.slowQ h s)

theorem innerRadius_continuous {a qbig} (hh : 0 < h) (hh1 : h < 1 / 2) :
    ContinuousOn (innerRadius h a) (LocalAngularDiagonal.localSlowDomain h qbig) := by
  intro s hs
  exact (continuousAt_const.mul
    (LocalAngularDiagonal.slowQ_smoothAt hh hh1 hs.1).continuousAt.sqrt).continuousWithinAt

theorem innerRadius_pos {a qbig} (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a)
    {s} (hs : s ∈ LocalAngularDiagonal.localSlowDomain h qbig) :
    0 < innerRadius h a s := by
  apply mul_pos (div_pos ha (by norm_num)) (sqrt_pos.2 ?_)
  exact (SimilarityCoordinates.coordinateQ_spec (a := 2 * h) (p := (1 - s.1, s.2))
    (by linarith) (by linarith) (sub_pos.2 hs.1)).1

theorem coefficient_smooth (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) {a b} (ha : 0 < a) (hab : a < b)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : PhysicalMeanJetBounds.NativeSupport h a b N U D.native)
    {qbig} (hq : qbig ≤ ChartScales.Q N) :
    ContDiffOn ℝ ∞ (coefficient D) (DirectAngularDiagonal.positiveDomain (LocalAngularDiagonal.localSlowDomain h qbig)) := by
  apply (LocalMeanPhysicalBounds.field_sublevel_smooth D hh hh1 ha hab hU hcover hsm hs hq).comp
    (show ContDiff ℝ ∞ radialSection by
        unfold radialSection AxisymmetricResidual.pack
        exact contDiff_fst.prodMk (((contDiff_snd.fst.smul_const (coordinateVector 0)).add
          ((contDiff_const (c := (0 : ℝ))).smul_const (coordinateVector 1))).add
            (contDiff_snd.snd.smul_const (coordinateVector 2)))).contDiffOn
  intro p hp
  change (radialSection p).1 < 1 ∧
    LocalAngularDiagonal.slowQ h (DirectAngularDiagonal.slowPoint (radialSection p)) < qbig
  rw [radialSection_slow]
  exact hp.1

theorem coefficient_vanishes (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) {a b} (ha : 0 < a) (hab : a < b)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hs : PhysicalMeanJetBounds.NativeSupport h a b N U D.native)
    {qbig} (hq : qbig ≤ ChartScales.Q N)
    p (hp : DirectAngularDiagonal.slowOfCyl p ∈ LocalAngularDiagonal.localSlowDomain h qbig)
    (hr : 0 ≤ p.2.1) (hinner : p.2.1 < innerRadius h a (DirectAngularDiagonal.slowOfCyl p)) :
    coefficient D p = 0 := by
  by_contra hne
  have ht : radialSection p ∈ PhysicalWaveSum.preterminal := hp.1
  have hb := (fun D
      hh hh1 {a b : ℝ} (ha : 0 < a) (hab : a < b)
      hU
      hcover
      (hs : PhysicalMeanJetBounds.NativeSupport h a b N U D.native)
      {w : SpaceTime} (ht : w ∈ PhysicalWaveSum.preterminal)
      (hq : PhysicalWaveSum.physicalQ h w ≤ ChartScales.Q N) (hne : D.field w ≠ 0) ↦ show innerRadius h a (DirectAngularDiagonal.slowPoint w) ≤ DirectAngularDiagonal.radius w by
      obtain ⟨n, hn, hqn, hnq⟩ := PhysicalMeanJetBounds.exists_comparable_band N (PhysicalWaveSum.physicalQ_pos hh hh1 ht) hq
      calc
        innerRadius h a (DirectAngularDiagonal.slowPoint w) = (a / 4) * sqrt (PhysicalWaveSum.physicalQ h w) := rfl
        _ ≤ (a / 4) * sqrt (ChartScales.Q n) :=
          mul_le_mul_of_nonneg_left (sqrt_le_sqrt hqn) (by positivity)
        _ = sqrt (ChartScales.Q n) * (a / 4) := mul_comm _ _
        _ ≤ sqrt (ChartScales.Q n) * PolarCharts.radius (PhysicalGraphBounds.scaledRadial n w) :=
          mul_le_mul_of_nonneg_left (show a / 4 ≤ PolarCharts.radius (PhysicalGraphBounds.scaledRadial n w) by
              exact (D.annulus_on_tsupport hh hh1 ha hab hU hs n hn ht (hcover (PhysicalStageSupport.comparable_graph_mem hh hh1 n (D.gap n) ht hqn hnq))
                  (by linarith : PhysicalWaveSum.physicalQ h w / 2 ≤ ChartScales.Q n) hnq.le
                  (subset_tsupport _ hne)).2.trans (PolarCharts.norm_le_radius _)) (sqrt_nonneg _)
        _ = DirectAngularDiagonal.radius w := ((fun n w ↦ show DirectAngularDiagonal.radius w = sqrt (ChartScales.Q n) *
            PolarCharts.radius (PhysicalGraphBounds.scaledRadial n w) by
            unfold DirectAngularDiagonal.radius
            rw [← PhysicalGraphBounds.unscale_radial n w,
              PolarCharts.radius_smul (rpow_pos_of_pos (ChartScales.Q_pos n) _),
              ← sqrt_eq_rpow]) n w).symm) D hh hh1 ha hab hU hcover hs ht (show PhysicalWaveSum.physicalQ h (radialSection p) ≤ ChartScales.Q N by
                  change LocalAngularDiagonal.slowQ h (DirectAngularDiagonal.slowPoint (radialSection p)) ≤ _
                  rw [radialSection_slow]
                  exact hp.2.le.trans hq) hne
  rw [radialSection_slow, (fun {p : DirectAngularDiagonal.CylPoint} (hp : 0 ≤ p.2.1) ↦ show DirectAngularDiagonal.radius (radialSection p) = p.2.1 by simp [radialSection, DirectAngularDiagonal.radius, PolarCharts.radius, sqrt_sq hp]) hr] at hb
  exact (not_lt_of_ge hb) hinner

noncomputable def coherentAngularData (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : PhysicalMeanJetBounds.NativeSupport h a b N U D.native)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    DirectAngularDiagonal.AngularData (LocalAngularDiagonal.localSlowDomain h qbig) where
  scalar := coefficient D
  smooth := coefficient_smooth D hh hh1 ha hab hU hcover hsm hs hq
  inner := innerRadius h a
  inner_continuous := innerRadius_continuous hh hh1
  inner_pos _ hp := innerRadius_pos hh hh1 ha hp
  vanishes := coefficient_vanishes D hh hh1 ha hab hU hcover hs hq

end Generic

/-! ## The fixed actual atlas and native moving support -/

open CorrectionInitialization.ActualPrimary ActualMeanPhysicalData
open CorrectionStep CorrectionState

section Actual

variable {degree : ℝ} {N Δ : ℕ}

theorem nativeSupport_of_moving
    (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ standardRegion.carrier ℝ)
    (Hm : GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
      commonGauge.radial.outer D.native) :
    PhysicalMeanJetBounds.NativeSupport h ActualInitialization.geometry.patch.a
      ActualInitialization.geometry.patch.b N standardRegion.carrier D.native :=
  fun n _ z hz hne => Hm.supported n z hz hne

noncomputable def actualAngularData
    (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ standardRegion.carrier ℝ)
    (Hm : GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
      commonGauge.radial.outer D.native)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    DirectAngularDiagonal.AngularData (LocalAngularDiagonal.localSlowDomain h qbig) :=
  coherentAngularData D outgoing.data.h_pos outgoing.data.h_lt_half
    ActualInitialization.geometry.patch.a_pos ActualInitialization.geometry.patch.a_lt_b
    standardRegion.isOpen (fun _ hx => hx) (fun n _ => Hm.smooth n)
    (nativeSupport_of_moving D Hm) qbig hq

@[simp] theorem actualAngularData_field
    (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ standardRegion.carrier ℝ)
    Hm
    qbig hq :
    DirectAngularDiagonal.angularField (actualAngularData D Hm qbig hq).scalar = D.angularField :=
  coefficient_angularField D

@[simp] theorem actualAngularData_inner
    (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ standardRegion.carrier ℝ)
    Hm
    qbig hq :
    (actualAngularData D Hm qbig hq).inner = innerRadius h ActualInitialization.geometry.patch.a := rfl

noncomputable def actualAngularSupport
    (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ standardRegion.carrier ℝ)
    (Hm : GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
      commonGauge.radial.outer D.native)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    MixedAxisPreservation.AngularSupport (MixedAxisPreservation.localDomain h qbig) :=
  MixedAxisPreservation.AngularSupport.ofAngularData (actualAngularData D Hm qbig hq) (fun _ hw => hw)

@[simp] theorem actualAngularSupport_field
    (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ standardRegion.carrier ℝ)
    Hm
    qbig hq :
    (actualAngularSupport D Hm qbig hq).field = D.angularField :=
  coefficient_angularField D

theorem actualAngularSupport_shrinkingSupport
    (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ standardRegion.carrier ℝ)
    Hm
    qbig hq :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.actualOuterConstant qbig
      (actualAngularSupport D Hm qbig hq).field := by simp_all [actualAngularData_field, PhysicalStageSupport.actual_coherent_support, nativeSupport_of_moving]

end Actual

/-! ## Initialized direct angular mean and actual temporal/rank streams -/

noncomputable def initialAngularData (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularData (initialAngularFamily B N0 N) (initial_mean_moving B N0).angular qbig hq

noncomputable def initialTemporalData (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularData (initialTemporalFamily B N0 N) (initialTemporal_moving B N0) qbig hq

noncomputable def initialRankData (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularData (initialRankFamily B N0 N) (initialRank_moving B N0) qbig hq

noncomputable def initialStreamData (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularData (initialStreamFamily B N0 N) (initialStream_moving B N0) qbig hq

@[simp] theorem initialAngularData_field B N0 N qbig hq :
    DirectAngularDiagonal.angularField (initialAngularData B N0 N qbig hq).scalar =
      (initialAngularFamily B N0 N).angularField := coefficient_angularField (initialAngularFamily B N0 N)

@[simp] theorem initialTemporalData_field B N0 N qbig hq :
    DirectAngularDiagonal.angularField (initialTemporalData B N0 N qbig hq).scalar =
      (initialTemporalFamily B N0 N).angularField := coefficient_angularField (initialTemporalFamily B N0 N)

@[simp] theorem initialRankData_field B N0 N qbig hq :
    DirectAngularDiagonal.angularField (initialRankData B N0 N qbig hq).scalar =
      (initialRankFamily B N0 N).angularField := coefficient_angularField (initialRankFamily B N0 N)

@[simp] theorem initialStreamData_field B N0 N qbig hq :
    DirectAngularDiagonal.angularField (initialStreamData B N0 N qbig hq).scalar =
      (initialStreamFamily B N0 N).angularField := coefficient_angularField (initialStreamFamily B N0 N)

noncomputable def initialAngularSupport (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularSupport (initialAngularFamily B N0 N) (initial_mean_moving B N0).angular qbig hq

noncomputable def initialTemporalSupport (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularSupport (initialTemporalFamily B N0 N) (initialTemporal_moving B N0) qbig hq

noncomputable def initialRankSupport (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularSupport (initialRankFamily B N0 N) (initialRank_moving B N0) qbig hq

noncomputable def initialStreamSupport (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularSupport (initialStreamFamily B N0 N) (initialStream_moving B N0) qbig hq

@[simp] theorem initialAngularSupport_field B N0 N qbig hq :
    (initialAngularSupport B N0 N qbig hq).field = (initialAngularFamily B N0 N).angularField :=
  coefficient_angularField (initialAngularFamily B N0 N)

@[simp] theorem initialTemporalSupport_field B N0 N qbig hq :
    (initialTemporalSupport B N0 N qbig hq).field = (initialTemporalFamily B N0 N).angularField :=
  coefficient_angularField (initialTemporalFamily B N0 N)

@[simp] theorem initialRankSupport_field B N0 N qbig hq :
    (initialRankSupport B N0 N qbig hq).field = (initialRankFamily B N0 N).angularField :=
  coefficient_angularField (initialRankFamily B N0 N)

@[simp] theorem initialStreamSupport_field B N0 N qbig hq :
    (initialStreamSupport B N0 N qbig hq).field = (initialStreamFamily B N0 N).angularField :=
  coefficient_angularField (initialStreamFamily B N0 N)

theorem initial_shrinkingSupport B N0 N qbig hq :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.actualOuterConstant qbig
        (initialAngularSupport B N0 N qbig hq).field ∧
      MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.actualOuterConstant qbig
        (initialTemporalSupport B N0 N qbig hq).field ∧
      MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.actualOuterConstant qbig
        (initialRankSupport B N0 N qbig hq).field ∧
      MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.actualOuterConstant qbig
        (initialStreamSupport B N0 N qbig hq).field :=
  ⟨actualAngularSupport_shrinkingSupport (initialAngularFamily B N0 N) (initial_mean_moving B N0).angular qbig hq,
    actualAngularSupport_shrinkingSupport (initialTemporalFamily B N0 N) (initialTemporal_moving B N0) qbig hq,
    actualAngularSupport_shrinkingSupport (initialRankFamily B N0 N) (initialRank_moving B N0) qbig hq,
    actualAngularSupport_shrinkingSupport (initialStreamFamily B N0 N) (initialStream_moving B N0) qbig hq⟩

/-! ## The literal iterated mean stages -/

section Cycles

variable {B N0 N : ℕ} {p : ℕ → CycleParameters (ActualInitialization.Index B N0)}

noncomputable def cycleAngularData (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularData ((initialCycleData H).angularIncrementFamily k)
    ((initialCycleData H).angularIncrement_moving k) qbig hq

noncomputable def cycleTemporalData (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularData ((initialCycleData H).temporalFamily k)
    ((initialCycleData H).temporal_moving k) qbig hq

noncomputable def cycleRankData (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularData ((initialCycleData H).rankFamily k)
    ((initialCycleData H).rank_moving k) qbig hq

noncomputable def cycleStreamData (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularData ((initialCycleData H).streamFamily k)
    ((initialCycleData H).stream_moving k) qbig hq

@[simp] theorem cycleAngularData_field (H : InitialCycleInput B N0 N p) k
    qbig hq :
    DirectAngularDiagonal.angularField (cycleAngularData H k qbig hq).scalar =
      ((initialCycleData H).angularIncrementFamily k).angularField :=
  coefficient_angularField ((initialCycleData H).angularIncrementFamily k)

@[simp] theorem cycleTemporalData_field (H : InitialCycleInput B N0 N p) k
    qbig hq :
    DirectAngularDiagonal.angularField (cycleTemporalData H k qbig hq).scalar =
      ((initialCycleData H).temporalFamily k).angularField :=
  coefficient_angularField ((initialCycleData H).temporalFamily k)

@[simp] theorem cycleRankData_field (H : InitialCycleInput B N0 N p) k
    qbig hq :
    DirectAngularDiagonal.angularField (cycleRankData H k qbig hq).scalar =
      ((initialCycleData H).rankFamily k).angularField :=
  coefficient_angularField ((initialCycleData H).rankFamily k)

@[simp] theorem cycleStreamData_field (H : InitialCycleInput B N0 N p) k
    qbig hq :
    DirectAngularDiagonal.angularField (cycleStreamData H k qbig hq).scalar =
      ((initialCycleData H).streamFamily k).angularField :=
  coefficient_angularField ((initialCycleData H).streamFamily k)

noncomputable def cycleAngularSupport (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularSupport ((initialCycleData H).angularIncrementFamily k)
    ((initialCycleData H).angularIncrement_moving k) qbig hq

noncomputable def cycleTemporalSupport (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularSupport ((initialCycleData H).temporalFamily k)
    ((initialCycleData H).temporal_moving k) qbig hq

noncomputable def cycleRankSupport (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularSupport ((initialCycleData H).rankFamily k)
    ((initialCycleData H).rank_moving k) qbig hq

noncomputable def cycleStreamSupport (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  actualAngularSupport ((initialCycleData H).streamFamily k)
    ((initialCycleData H).stream_moving k) qbig hq

@[simp] theorem cycleAngularSupport_field (H : InitialCycleInput B N0 N p) k
    qbig hq :
    (cycleAngularSupport H k qbig hq).field =
      ((initialCycleData H).angularIncrementFamily k).angularField :=
  coefficient_angularField ((initialCycleData H).angularIncrementFamily k)

@[simp] theorem cycleTemporalSupport_field (H : InitialCycleInput B N0 N p) k
    qbig hq :
    (cycleTemporalSupport H k qbig hq).field =
      ((initialCycleData H).temporalFamily k).angularField :=
  coefficient_angularField ((initialCycleData H).temporalFamily k)

@[simp] theorem cycleRankSupport_field (H : InitialCycleInput B N0 N p) k
    qbig hq :
    (cycleRankSupport H k qbig hq).field =
      ((initialCycleData H).rankFamily k).angularField :=
  coefficient_angularField ((initialCycleData H).rankFamily k)

@[simp] theorem cycleStreamSupport_field (H : InitialCycleInput B N0 N p) k
    qbig hq :
    (cycleStreamSupport H k qbig hq).field =
      ((initialCycleData H).streamFamily k).angularField :=
  coefficient_angularField ((initialCycleData H).streamFamily k)

theorem cycle_shrinkingSupport (H : InitialCycleInput B N0 N p) k
    qbig hq :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.actualOuterConstant qbig
        (cycleAngularSupport H k qbig hq).field ∧
      MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.actualOuterConstant qbig
        (cycleTemporalSupport H k qbig hq).field ∧
      MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.actualOuterConstant qbig
        (cycleRankSupport H k qbig hq).field ∧
      MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.actualOuterConstant qbig
        (cycleStreamSupport H k qbig hq).field :=
  ⟨actualAngularSupport_shrinkingSupport ((initialCycleData H).angularIncrementFamily k)
      ((initialCycleData H).angularIncrement_moving k) qbig hq,
    actualAngularSupport_shrinkingSupport ((initialCycleData H).temporalFamily k)
      ((initialCycleData H).temporal_moving k) qbig hq,
    actualAngularSupport_shrinkingSupport ((initialCycleData H).rankFamily k)
      ((initialCycleData H).rank_moving k) qbig hq,
    actualAngularSupport_shrinkingSupport ((initialCycleData H).streamFamily k)
      ((initialCycleData H).stream_moving k) qbig hq⟩

end Cycles

end NavierStokes.ActualMeanStageData
