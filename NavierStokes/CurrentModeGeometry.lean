module

public import NavierStokes.ActualCurrentWaveSupport
public import NavierStokes.CurrentPhysicalModeGerms
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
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

@[expose] public section

/-!
# Geometry of the actual current-mode evaluation point

The physical validity band and the closed nominal radial interval place
the normalized Cartesian coordinates in a fixed compact annulus.  The
same current common-cover chart has the actual native slow domain and
exactly the physical profile radius.
-/

noncomputable section

namespace NavierStokes.CurrentModeGeometry

open Set Function Filter ProblemStatement CorrectionInitialization
open scoped Topology ContDiff


noncomputable def chartInner : ℝ := PrimaryTargetBounds.leftRadius ActualPrimary.nominal / 4

noncomputable def chartOuter : ℝ := 2 * PrimaryTargetBounds.rightRadius ActualPrimary.nominal

theorem chartInner_pos : 0 < chartInner :=
  div_pos (PrimaryTargetBounds.leftRadius_pos ActualPrimary.nominal) (by norm_num)

/-- The annulus is derived from the actual physical ratio, independently
of any field support or coherent-family assumption. -/
theorem scaledRadial_mem_annulus n {w}
    (hw : w ∈ ValidDyadicBandCover.band ActualPrimary.h n)
    (hr : ActualCurrentWaveSupport.profileRadius ActualPrimary.h w ∈
      Icc (PrimaryTargetBounds.leftRadius ActualPrimary.nominal)
        (PrimaryTargetBounds.rightRadius ActualPrimary.nominal)) :
    PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus chartInner chartOuter := by
  have hc : PhysicalWaveSum.physicalQ ActualPrimary.h w / 2 ≤ ChartScales.Q n ∧
      ChartScales.Q n ≤ 2 * PhysicalWaveSum.physicalQ ActualPrimary.h w := by
    constructor <;> linarith [hw.2.1, hw.2.2]
  have hC := PhysicalMeanJetBounds.graph_length_bounds ActualPrimary.outgoing.data.h_pos
    ActualPrimary.outgoing.data.h_lt_half n 0 hw.1 hc.1 hc.2
  have hB := PhysicalMeanJetBounds.graph_length_pos ActualPrimary.outgoing.data.h_pos
    ActualPrimary.outgoing.data.h_lt_half n 0 hw.1
  have hA : (PhysicalMeanJetBounds.graph ActualPrimary.h n 0 w).1 /
      VariableGaugeMean.qLength (2 * ActualPrimary.h)
        (PhysicalMeanJetBounds.graph ActualPrimary.h n 0 w).2.1 ∈
      Icc (PrimaryTargetBounds.leftRadius ActualPrimary.nominal)
        (PrimaryTargetBounds.rightRadius ActualPrimary.nominal) := by
    rw [ActualCurrentWaveSupport.graph_profileRadius_eq ActualPrimary.outgoing.data.h_pos
      ActualPrimary.outgoing.data.h_lt_half n 0 hw.1]
    exact hr
  have hG := (le_div_iff₀ hB).1 hA.1
  have hF := (div_le_iff₀ hB).1 hA.2
  have ha := PrimaryTargetBounds.leftRadius_pos ActualPrimary.nominal
  have hb := PrimaryTargetBounds.rightRadius_pos ActualPrimary.nominal
  have hD : PrimaryTargetBounds.leftRadius ActualPrimary.nominal / 2 ≤
      (PhysicalMeanJetBounds.graph ActualPrimary.h n 0 w).1 := by
        nlinarith [hC.1]
  have hE : (PhysicalMeanJetBounds.graph ActualPrimary.h n 0 w).1 ≤
      2 * PrimaryTargetBounds.rightRadius ActualPrimary.nominal := by
        nlinarith [hC.2]
  rw [PhysicalMeanJetBounds.graph_radius] at hD hE
  refine ⟨?_, ?_⟩
  · grind [chartOuter, Metric.mem_closedBall, dist_zero_right, PolarCharts.norm_le_radius]
  · change PrimaryTargetBounds.leftRadius ActualPrimary.nominal / 4 ≤
            ‖PhysicalGraphBounds.scaledRadial n w‖
    linarith only [hD, PolarCharts.radius_le_two_norm (PhysicalGraphBounds.scaledRadial n w)]

/-- The literal current common-cover evaluation point used in the
physical mode estimates. -/
noncomputable def point (a : ℝ) (i : PolarCharts.Index) (n : ℕ) (w : SpaceTime) :
    PhysicalParticularWave.WaveSpace :=
  CurrentPhysicalChartJets.chartMap a i
    (PhysicalWaveSum.commonLift ActualPrimary.h n (CurrentPhysicalModeGerms.commonGap n) w)

theorem point_eq_nativeMap n {a} (ha : 0 < a) i
    {w} (hc : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    point a i n w = PhysicalParticularWave.nativeMap ActualPrimary.h (ChartScales.Q n)
      (CommonWindow.index ActualPrimary.h n)
      (PhysicalCurlCovariance.polarCoordinates (Real.sqrt (ChartScales.Q n) * a) i w) :=
  (CurrentPhysicalModeGerms.nativeMap_commonChart n ha i hc).symm

theorem point_mem_nativeDomain n {a} (ha : 0 < a) i
    {w} (hw : w ∈ ValidDyadicBandCover.band ActualPrimary.h n)
    (hc : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    point a i n w ∈ ActualCurrentParticularPhysical.nativeDomain := by
  rw [point_eq_nativeMap n ha i hc,
    ActualCurrentParticularPhysical.nativeMap_polar_mem_iff]
  exact ⟨ActualCurrentWaveSupport.nativePoint_parameterDomain n hw, mem_univ _⟩

theorem point_profileRadius n {a} (ha : 0 < a) i
    {w} (ht : w.1 < 1)
    (hc : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    ActualWaveRegularityData.radius (ActualWaveRegularity.particularChart.symm (point a i n w)) =
      ActualCurrentWaveSupport.profileRadius ActualPrimary.h w := by
  rw [point_eq_nativeMap n ha i hc, CurrentPhysicalModeGerms.physical_polarCoordinates n ha i hc]
  rw [(show ActualWaveRegularityData.radius (ActualWaveRegularity.particularChart.symm
      (PhysicalParticularWave.nativeMap ActualPrimary.h (ChartScales.Q n)
        (CommonWindow.index ActualPrimary.h n) (ResidualPolarGraph.cylindricalPoint a i n w))) =
      ActualCoreSupport.radialRatio
        (ActualCarrierTransport.associatedPoint
          (ActualCurrentParticularPhysical.nativePoint n w).1.1
          (ActualCurrentParticularPhysical.nativePoint n w).2) by
      change (PhysicalParticularWave.nativeMap ActualPrimary.h (ChartScales.Q n)
          (CommonWindow.index ActualPrimary.h n) (ResidualPolarGraph.cylindricalPoint a i n w)).1.1.1 /
          VariableGaugeMean.qLength (2 * ActualPrimary.h)
            (PhysicalParticularWave.nativeMap ActualPrimary.h (ChartScales.Q n)
              (CommonWindow.index ActualPrimary.h n) (ResidualPolarGraph.cylindricalPoint a i n w)).1.1.2 =
        (ActualCurrentParticularPhysical.nativePoint n w).1.1.1 /
          VariableGaugeMean.qLength (2 * ActualPrimary.h)
            (ActualCurrentParticularPhysical.nativePoint n w).1.1.2
      simp [PhysicalParticularWave.nativeMap, PhysicalParticularWave.waveEquiv_apply,
        PhysicalResidualBridge.ScaledGraph.map, ResidualPolarGraph.cylindricalPoint,
        ActualCurrentParticularPhysical.nativePoint, ActualCurrentParticularPhysical.cylinderPoint,
        AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_two]), ActualCurrentWaveSupport.nativePoint_profileRadius n ht]

end NavierStokes.CurrentModeGeometry
