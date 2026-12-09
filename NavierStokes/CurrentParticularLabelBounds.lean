module

public import NavierStokes.ActualCurrentWaveSupport
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import NavierStokes.LabelSumBounds
open Real

@[expose] public section

/-!
# Physical jet bounds for the actual current particular label sum

The closed label windows bound the number of contributing spatial labels.
The two column choices are retained by the signed-label map and are already
included in the 2250-color palette.  The finite harmonic sum remains explicit.
-/

noncomputable section

namespace NavierStokes.CurrentParticularLabelBounds

open Set Function Filter ProblemStatement
open CorrectionState CorrectionStep CorrectionInitialization.ActualPrimary
open scoped Topology ContDiff BigOperators


abbrev Label (B N0 : ℕ) := ActualCurrentParticularPhysical.Label B N0

variable {B N0 : ℕ}

noncomputable def signedLabel (l : Label B N0) : SlotColoring.Label :=
  ActualPrimaryCovariance.signedLabelOf (l.2, l.1)

theorem signedLabel_injective : Injective (signedLabel (B := B) (N0 := N0)) := by
  intro l k he
  have hk := ActualPrimaryCovariance.signedLabelOf_injective he
  exact Prod.ext (congrArg Prod.snd hk) (congrArg Prod.fst hk)

noncomputable def windowPosition (w : SpaceTime) : SlotColoring.Position :=
  ![AnnularEndpoint.radius w, w.2 2, 1 - w.1]

noncomputable def window (w : SpaceTime) : LabelSumBounds.WindowPoint :=
  (SquaredPartition.logCoordinate (PhysicalWaveSum.physicalQ h w), windowPosition w)

noncomputable def chartPoint (n : ℕ) (w : SpaceTime) : LocalSignedRequest.Point :=
  ActualCarrierTransport.associatedPoint
    (ActualCurrentParticularPhysical.nativePoint n w).1.1
    (ActualCurrentParticularPhysical.nativePoint n w).2

theorem chartPoint_time_pos n {w}
    (hw : w ∈ ValidDyadicBandCover.band h n) : 0 < (chartPoint n w).2.1.1 :=
  (ActualCurrentWaveSupport.nativePoint_parameterDomain n hw).1

/-- Full refined support, including the native dyadic factor and the slow
mask, puts a physical point in its actual signed label's closed window. -/
theorem refinedCarrier_window (l : Label B N0) n {w}
    (hw : w ∈ ValidDyadicBandCover.band h n)
    (hs : chartPoint n w ∈ ActualCoreSupport.refinedCarrier (l.2, l.1) n) :
    window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l) := by
  have hT := chartPoint_time_pos n hw
  obtain ⟨hb, _, hq⟩ := (ActualCoreSupport.mem_refinedCarrier_iff (l.2, l.1) n hT).1 hs
  obtain ⟨k, hk⟩ := hb
  have hD : ActualPrimaryCovariance.nativePoint n (chartPoint n w) l.2 ∈
      tsupport (PrimaryRepresentatives.nativeMask (BaseChartJets.cellBand l.2)
        (PrimaryGeometryAssembly.label nominal l.2).2) := hk.1
  have hB := (fun L
      j {p : PhaseCalculus.Slow}
      (hp : p ∈ tsupport (PrimaryRepresentatives.nativeMask (BaseChartJets.cellBand L)
        (PrimaryGeometryAssembly.label nominal L).2)) ↦ show position L p ∈ SlotColoring.physicalBox (CoordinateAlgebra.D h) (signedLabel (j, L)) by
      intro i
      have hA : 0 < ChartScales.Q (BaseChartJets.cellBand L) ^
          SlotColoring.axisExponent (CoordinateAlgebra.D h) i :=
        rpow_pos_of_pos (ChartScales.Q_pos _) _
      have he : position L p i =
          ChartScales.Q (BaseChartJets.cellBand L) ^ SlotColoring.axisExponent (CoordinateAlgebra.D h) i *
            PrimaryRepresentatives.position p i := by
        fin_cases i <;> simp [position, PrimaryRepresentatives.position,
          SlotColoring.axisExponent, sqrt_eq_rpow]
      change |position L p i - SlotColoring.width (CoordinateAlgebra.D h) i
          (BaseChartJets.cellBand L) * (((PrimaryGeometryAssembly.label nominal L).2 i : ℤ) : ℝ)| ≤
        2 * SlotColoring.width (CoordinateAlgebra.D h) i (BaseChartJets.cellBand L)
      rw [he]
      simp [PrimaryRepresentatives.width_eq_scaled_spacing]
      rw [show ChartScales.Q (BaseChartJets.cellBand L) ^ SlotColoring.axisExponent (CoordinateAlgebra.D h) i *
          PrimaryRepresentatives.position p i -
          (ChartScales.Q (BaseChartJets.cellBand L) ^ SlotColoring.axisExponent (CoordinateAlgebra.D h) i *
            SquaredPartition.nativeSpacing (BaseChartJets.cellBand L)) *
              (((PrimaryGeometryAssembly.label nominal L).2 i : ℤ) : ℝ) =
          ChartScales.Q (BaseChartJets.cellBand L) ^ SlotColoring.axisExponent (CoordinateAlgebra.D h) i *
            (PrimaryRepresentatives.position p i - SquaredPartition.nativeSpacing (BaseChartJets.cellBand L) *
              (((PrimaryGeometryAssembly.label nominal L).2 i : ℤ) : ℝ)) by ring]
      rw [abs_mul, abs_of_pos hA]
      have hi := mul_le_mul_of_nonneg_left ((PrimaryRepresentatives.nativeMask_tsupport_subset L.val.property.1
          (PrimaryGeometryAssembly.label nominal L).2 hp) i) hA.le
      rw [one_mul] at hi
      refine hi.trans ?_
      have hn := mul_nonneg hA.le (SquaredPartition.nativeSpacing_pos L.val.property.1).le
      have he := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 by norm_num) hn
      simp [one_mul] at he
      exact he) l.2 l.1 hD
  rw [ActualPrimaryCovariance.nativePoint_position, (fun n w ↦ show physicalPosition n (chartPoint n w) = windowPosition w by
      have hs := ActualCurrentWaveSupport.nativePoint_slow n w
      have hp (a : ℝ) : ChartScales.Q n ^ a * ChartScales.Q n ^ (-a) = 1 := by
        rw [← rpow_add (ChartScales.Q_pos n)]
        simp
      funext i
      fin_cases i
      · change sqrt (ChartScales.Q n) *
                (ActualCurrentParticularPhysical.nativePoint n w).1.1.1 = AnnularEndpoint.radius w
        rw [(ActualCurrentWaveSupport.nativePoint_radius n w), sqrt_eq_rpow, ← mul_assoc, hp, one_mul]
      · change ChartScales.Q n ^ CoordinateAlgebra.D h *
                (ActualCurrentParticularPhysical.nativePoint n w).1.1.2.2 = w.2 2
        rw [hs, ← mul_assoc, hp, one_mul]
      · change ChartScales.Q n *
                (ActualCurrentParticularPhysical.nativePoint n w).1.1.2.1 = 1 - w.1
        rw [hs, mul_div_cancel₀ _ ((ChartScales.Q_pos n).ne')])] at hB
  have he := ActualPrimaryCovariance.nativePoint_scale n hT l.2
  change ChartScales.Q (BaseChartJets.cellBand l.2) *
    ActualCoreSupport.nativeQ (l.2, l.1) n (chartPoint n w) =
      physicalScale n (chartPoint n w) at he
  rw [(fun {w : SpaceTime} ht ↦ show physicalScale n (chartPoint n w) = PhysicalWaveSum.physicalQ h w by
      change ChartScales.Q n * SimilarityCoordinates.coordinateQ (2 * h)
        (ActualCurrentParticularPhysical.nativePoint n w).1.1.2 = _
      rw [ActualCurrentWaveSupport.nativePoint_coordinateQ n ht]
      field_simp [(ChartScales.Q_pos n).ne']) hw.1] at he
  have hC := PhysicalWaveSum.logCoordinate_in_band
    (PhysicalWaveSum.physicalQ_pos outgoing.data.h_pos outgoing.data.h_lt_half hw.1) (show ChartScales.Q (BaseChartJets.cellBand l.2) / 2 ≤ PhysicalWaveSum.physicalQ h w by
        have hb := mul_le_mul_of_nonneg_left hq.1 (ChartScales.Q_pos (BaseChartJets.cellBand l.2)).le
        linarith) (show PhysicalWaveSum.physicalQ h w ≤ 2 * ChartScales.Q (BaseChartJets.cellBand l.2) by
        have hb := mul_le_mul_of_nonneg_left hq.2 (ChartScales.Q_pos (BaseChartJets.cellBand l.2)).le
        linarith)
  refine ⟨?_, hB⟩
  change SquaredPartition.logCoordinate (PhysicalWaveSum.physicalQ h w) ∈
    Icc ((BaseChartJets.cellBand l.2 : ℝ) - 2) ((BaseChartJets.cellBand l.2 : ℝ) + 2)
  constructor <;> linarith [hC.1, hC.2]

theorem current_modes_window
    (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (x : CycleState (Label B N0)) l
    (hs : HarmonicSourceSupport.InputSupportOn ActualInitialization.geometry.domain
      (ActualCoreSupport.refinedCarrier (l.2, l.1)) (x.coefficients.blocks l)
      (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l))
    j n {w} (hw : w ∈ ValidDyadicBandCover.band h n) :
    (ActualCurrentParticularPhysical.localPotentialMode x l j n w ≠ 0 →
      window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l)) ∧
    (ActualCurrentParticularPhysical.localPressureMode x l j n w ≠ 0 →
      window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l)) := by
  have hm := ActualCurrentWaveSupport.current_modes_support hN x l hs j n hw
  exact ⟨fun hv => refinedCarrier_window l n hw (hm.1 hv),
    fun hv => refinedCarrier_window l n hw (hm.2 hv)⟩

/-! ## Finite harmonic sums with uniform spatial multiplicity -/

section Summation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spatial factor is 2250, independently of the number of labels.
Different harmonics may retain different constants. All jet hypotheses
are pointwise at `w`; the open band is used only for support and germs. -/
theorem finite_modes_jet_bound n {w}
    (hw : w ∈ ValidDyadicBandCover.band h n)
    F J (f : Label B N0 → ℤ → SpaceTime → E)
    (m : ℕ)
    (hf : ∀ l ∈ F, ∀ j ∈ J, ContDiffAt ℝ m (f l j) w)
    (hs : ∀ l ∈ F, ∀ j ∈ J, ∀ y ∈ ValidDyadicBandCover.band h n, f l j y ≠ 0 →
      window y ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l))
    (C : ℤ → ℝ) (hC : ∀ j ∈ J, 0 ≤ C j)
    (hb : ∀ l ∈ F, ∀ j ∈ J,
      window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l) →
      ‖iteratedFDeriv ℝ m (f l j) w‖ ≤ C j) :
    ‖iteratedFDeriv ℝ m (∑ l ∈ F, ∑ j ∈ J, f l j ·) w‖ ≤
      2250 * ∑ j ∈ J, C j := by
  have hj (j : ℤ) (hj : j ∈ J) :
      ‖iteratedFDeriv ℝ m (∑ l ∈ F, f l j ·) w‖ ≤ 2250 * C j :=
    LabelSumBounds.finite_sum_jet_bound
      (ValidDyadicBandCover.band_open outgoing.data.h_pos outgoing.data.h_lt_half n) hw
      F signedLabel signedLabel_injective.injOn (fun l _ => (fun l ↦ (l.2.val.property.1 : 1 ≤ (signedLabel l).1)) l)
      (CoordinateAlgebra.D h) window ((fun {w : SpaceTime} ht ↦ show ContinuousAt window w by
          exact (((continuousAt_log (PhysicalWaveSum.physicalQ_pos outgoing.data.h_pos outgoing.data.h_lt_half ht).ne').comp ((PhysicalWaveSum.physicalQ_smoothAt outgoing.data.h_pos
              outgoing.data.h_lt_half ht).continuousAt)).neg.div_const _).prodMk
            (show Continuous windowPosition by
                apply continuous_pi
                intro i
                fin_cases i
                · exact AnnularEndpoint.radius_continuous
                · exact (EuclideanSpace.proj 2).continuous.comp continuous_snd
                · exact continuous_const.sub continuous_fst).continuousAt) hw.1) (f · j) m
      (fun l hl => hf l hl j hj) (fun l hl => hs l hl j hj) (hC j hj)
      (fun l hl => hb l hl j hj)
  rw [(show (∑ l ∈ F, ∑ j ∈ J, f l j ·) =
      (∑ j ∈ J, ∑ l ∈ F, f l j ·) by
      funext y
      exact Finset.sum_comm), PhysicalWaveSum.iteratedFDeriv_finset_sum_at J (fun j hj ↦ ((ContDiffAt.sum (fun l hl => hf l hl j hj)) : ContDiffAt ℝ m (∑ l ∈ F, f l j ·) w))]
  calc
    _ ≤ ∑ j ∈ J, ‖iteratedFDeriv ℝ m (∑ l ∈ F, f l j ·) w‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ J, 2250 * C j := Finset.sum_le_sum hj
    _ = 2250 * ∑ j ∈ J, C j := by rw [Finset.mul_sum]

end Summation

section ActualSums

variable (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (x : CycleState (Label B N0))
    (hs : ∀ l, HarmonicSourceSupport.InputSupportOn ActualInitialization.geometry.domain
      (ActualCoreSupport.refinedCarrier (l.2, l.1)) (x.coefficients.blocks l)
      (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l))
    (n m : ℕ) {w : SpaceTime} (hw : w ∈ ValidDyadicBandCover.band h n)

include hN hs hw

theorem localPotential_jet_bound (C : ℤ → ℝ)
    (hC : ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, 0 ≤ C j)
    (hf : ∀ l ∈ x.coefficients.labels n,
      ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      ContDiffAt ℝ m (ActualCurrentParticularPhysical.localPotentialMode x l j n) w)
    (hb : ∀ l ∈ x.coefficients.labels n,
      ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l) →
      ‖iteratedFDeriv ℝ m (ActualCurrentParticularPhysical.localPotentialMode x l j n) w‖ ≤ C j) :
    ‖iteratedFDeriv ℝ m (ActualCurrentParticularPhysical.localPotential x n) w‖ ≤
      2250 * ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, C j :=
  finite_modes_jet_bound n hw (x.coefficients.labels n)
    (ParticularWaveAssembly.modes x.coefficients.residualBand)
    (fun l j => ActualCurrentParticularPhysical.localPotentialMode x l j n) m hf
    (fun l _ j _ _y hy => (current_modes_window hN x l (hs l) j n hy).1) C hC hb

theorem localPressure_jet_bound (C : ℤ → ℝ)
    (hC : ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, 0 ≤ C j)
    (hf : ∀ l ∈ x.coefficients.labels n,
      ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      ContDiffAt ℝ m (ActualCurrentParticularPhysical.localPressureMode x l j n) w)
    (hb : ∀ l ∈ x.coefficients.labels n,
      ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l) →
      ‖iteratedFDeriv ℝ m (ActualCurrentParticularPhysical.localPressureMode x l j n) w‖ ≤ C j) :
    ‖iteratedFDeriv ℝ m (ActualCurrentParticularPhysical.localPressure x n) w‖ ≤
      2250 * ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, C j :=
  finite_modes_jet_bound n hw (x.coefficients.labels n)
    (ParticularWaveAssembly.modes x.coefficients.residualBand)
    (fun l j => ActualCurrentParticularPhysical.localPressureMode x l j n) m hf
    (fun l _ j _ _y hy => (current_modes_window hN x l (hs l) j n hy).2) C hC hb

end ActualSums

/-! ## The incoming actual invariant supplies all mode regularity -/

section Invariant

variable {σ : ℝ} {x : CycleState (ActualInitialization.Index B N0)}
    (H : ActualParticularCycleData.Invariant σ x)
    (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)

include H hN

/-- Per-mode physical smoothness on the whole open valid band, including
the axis. The invariant supplies source regularity and the actual raw
boundary values; at the axis the retained support gives a zero germ. -/
theorem current_modes_contDiffAt (l : Label B N0) j (hj : j ≠ 0) n
    {w} (hw : w ∈ ValidDyadicBandCover.band h n) :
    ContDiffAt ℝ ∞ (ActualCurrentParticularPhysical.localPotentialMode
      (ActualCycleParameters.particularState x) l j n) w ∧
    ContDiffAt ℝ ∞ (ActualCurrentParticularPhysical.localPressureMode
      (ActualCycleParameters.particularState x) l j n) w := by
  by_cases ha : PhysicalGraphBounds.radialProjection w = 0
  · have hs : HarmonicSourceSupport.InputSupportOn ActualInitialization.geometry.domain
        (ActualCoreSupport.refinedCarrier (l.2, l.1))
        ((ActualCycleParameters.particularState x).coefficients.blocks l)
        ((ActualCycleParameters.particularState x).coefficients.gaussian l)
        ((ActualCycleParameters.particularState x).coefficients.aliasCoefficients l) :=
      H.inputSupport (l.2, l.1)
    have hh := ActualCurrentWaveSupport.current_mode_annulus hN
      (ActualCycleParameters.particularState x) l hs j 0
    exact ⟨contDiffAt_const.congr_of_eventuallyEq
      (hh.1.axis_zero_germ outgoing.data.h_pos outgoing.data.h_lt_half
        (PrimaryTargetBounds.leftRadius_pos nominal) (Nat.zero_le n) hw ha),
      contDiffAt_const.congr_of_eventuallyEq
      (hh.2.axis_zero_germ outgoing.data.h_pos outgoing.data.h_lt_half
        (PrimaryTargetBounds.leftRadius_pos nominal) (Nat.zero_le n) hw ha)⟩
  · have hA : 0 < ‖PhysicalGraphBounds.radialProjection w‖ := norm_pos_iff.2 ha
    exact ActualCurrentParticularPhysical.localModes_contDiffAt_of_invariant H hN
      (l.2, l.1) j hj n hA
      (PhysicalWaveSum.chooseChart ‖PhysicalGraphBounds.radialProjection w‖
        (PhysicalGraphBounds.radialProjection w)) (ActualCurrentParticularPhysical.chosenChart_valid ha) (⟨ActualCurrentWaveSupport.nativePoint_parameterDomain n hw, mem_univ _⟩ : ActualCurrentParticularPhysical.nativePoint n w ∈
        ActualCurrentParticularPhysical.nativeDomain)

omit H hN in
theorem nat_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

theorem localPotential_jet_bound_of_invariant n m {w}
    (hw : w ∈ ValidDyadicBandCover.band h n) (C : ℤ → ℝ)
    (hC : ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, 0 ≤ C j)
    (hb : ∀ l ∈ (ActualCycleParameters.particularState x).coefficients.labels n,
      ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l) →
      ‖iteratedFDeriv ℝ m (ActualCurrentParticularPhysical.localPotentialMode
        (ActualCycleParameters.particularState x) l j n) w‖ ≤ C j) :
    ‖iteratedFDeriv ℝ m (ActualCurrentParticularPhysical.localPotential
      (ActualCycleParameters.particularState x) n) w‖ ≤
      2250 * ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, C j := localPotential_jet_bound hN (ActualCycleParameters.particularState x)
    (fun l => H.inputSupport (l.2, l.1)) n m hw C hC
    (fun l _ j hj => (current_modes_contDiffAt H hN l j
      ((ParticularWaveAssembly.mem_modes _ _).1 hj).1 n hw).1.of_le (nat_le_infty m)) hb

theorem localPressure_jet_bound_of_invariant n m {w}
    (hw : w ∈ ValidDyadicBandCover.band h n) (C : ℤ → ℝ)
    (hC : ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, 0 ≤ C j)
    (hb : ∀ l ∈ (ActualCycleParameters.particularState x).coefficients.labels n,
      ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l) →
      ‖iteratedFDeriv ℝ m (ActualCurrentParticularPhysical.localPressureMode
        (ActualCycleParameters.particularState x) l j n) w‖ ≤ C j) :
    ‖iteratedFDeriv ℝ m (ActualCurrentParticularPhysical.localPressure
      (ActualCycleParameters.particularState x) n) w‖ ≤
      2250 * ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, C j := localPressure_jet_bound hN (ActualCycleParameters.particularState x)
    (fun l => H.inputSupport (l.2, l.1)) n m hw C hC
    (fun l _ j hj => (current_modes_contDiffAt H hN l j
      ((ParticularWaveAssembly.mem_modes _ _).1 hj).1 n hw).2.of_le (nat_le_infty m)) hb

end Invariant

end NavierStokes.CurrentParticularLabelBounds
