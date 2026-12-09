module

public import NavierStokes.ActualSignedPhysicalData
public import NavierStokes.ActualPolarCoverage
public import NavierStokes.ActualSignedPotentialCoherence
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
public import Init.Tactics
open Real

@[expose] public section

/-!
# Geometry for current signed waves in physical polar charts

The actual active annulus is covered for every band whose physical scale
ratio lies in `(1/2,2)`.  An explicit change of the chart radius identifies
the scaled Cartesian lift with the full native cylindrical graph.
-/

noncomputable section

namespace NavierStokes.ActualSignedPhysicalGeometry

open Set Function Filter ProblemStatement PhysicalWaveSum
open PhysicalGraphBounds PhysicalMeanJetBounds
open CorrectionInitialization CorrectionInitialization.ActualPrimary
open scoped Topology ContDiff


/-- The annulus estimate uses only comparability of the two positive scales,
so it holds throughout the full open native scale window. -/
theorem annulus_of_ratio n {w} (hw : w ∈ preterminal)
    (hactive : w ∈ ActualPolarCoverage.active)
    (hq : physicalQ h w / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2) :
    scaledRadial n w ∈ annulus ActualPolarCoverage.inner ActualPolarCoverage.outer := by
  have hQ := ChartScales.Q_pos n
  have hB := graph_length_pos outgoing.data.h_pos outgoing.data.h_lt_half n 0 hw
  have hC := graph_length_bounds outgoing.data.h_pos outgoing.data.h_lt_half n 0 hw (show physicalQ h w / 2 ≤ ChartScales.Q n by
      have he := (div_lt_iff₀ hQ).1 hq.2
      linarith) (show ChartScales.Q n ≤ 2 * physicalQ h w by
      have he := (lt_div_iff₀ hQ).1 hq.1
      linarith)
  have hr := ActualPolarCoverage.graph_profileRadius_mem nominal n 0 hw hactive
  have hF := (le_div_iff₀ hB).1 hr.1
  have hE := (div_le_iff₀ hB).1 hr.2
  have ha := PrimaryTargetBounds.leftRadius_pos nominal
  have hb := PrimaryTargetBounds.rightRadius_pos nominal
  have hA : PrimaryTargetBounds.leftRadius nominal / 2 ≤ (graph h n 0 w).1 := by
    nlinarith [hC.1]
  have hD : (graph h n 0 w).1 ≤ 2 * PrimaryTargetBounds.rightRadius nominal := by
    nlinarith [hC.2]
  rw [graph_radius] at hA hD
  refine ⟨?_, ?_⟩
  · grind [ActualPolarCoverage.outer, Metric.mem_closedBall, dist_zero_right, PolarCharts.norm_le_radius]
  · change PrimaryTargetBounds.leftRadius nominal / 4 ≤ ‖scaledRadial n w‖
    linarith only [hA, PolarCharts.radius_le_two_norm (scaledRadial n w)]

theorem chart_exists_of_ratio n {w} (hw : w ∈ preterminal)
    (hactive : w ∈ ActualPolarCoverage.active)
    (hq : physicalQ h w / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2) :
    ∃ j,
      scaledRadial n w ∈ PolarCharts.chartDomain ActualPolarCoverage.inner j := by
  obtain ⟨j, hj⟩ := PolarCharts.annulus_covered ActualPolarCoverage.inner_pos
    (annulus_of_ratio n hw hactive hq)
  exact ⟨j, PolarCharts.sector_subset_chartDomain ActualPolarCoverage.inner_pos j hj⟩

/-- The exact unscaled chart radius corresponding to a native chart radius. -/
noncomputable def chartRadius (a : ℝ) (n : ℕ) : ℝ :=
  a / ChartScales.Q n ^ (-(1 / 2 : ℝ))

theorem chartRadius_pos {a} (ha : 0 < a) n : 0 < chartRadius a n :=
  div_pos ha (rpow_pos_of_pos (ChartScales.Q_pos n) _)

theorem physical_chart_mem n {a} j {w}
    (hchart : scaledRadial n w ∈ PolarCharts.chartDomain a j) :
    radialProjection w ∈ PolarCharts.chartDomain (chartRadius a n) j := by
  exact (fun {a c : ℝ} (hc : 0 < c) 
   {p : PolarCharts.Plane} (hp : c • p ∈ PolarCharts.chartDomain a j) ↦ show p ∈ PolarCharts.chartDomain (a / c) j by
      change a / 4 < (PolarCharts.rotate j (c • p)).1 at hp
      rw [PolarCharts.rotate_smul] at hp
      change a / 4 < c * (PolarCharts.rotate j p).1 at hp
      change (a / c) / 4 < (PolarCharts.rotate j p).1
      calc
        (a / c) / 4 = (a / 4) / c := by ring
        _ < _ := (div_lt_iff₀ hc).2 (by simpa [mul_comm] using hp)) (rpow_pos_of_pos (ChartScales.Q_pos n) _) hchart

/-- The scaled and unscaled charts have exactly the same angle. -/
theorem physical_chart_scale n {a} (ha : 0 < a)
    j {w}
    (hchart : scaledRadial n w ∈ PolarCharts.chartDomain a j) :
    PolarCharts.chart a j (scaledRadial n w) =
      (ChartScales.Q n ^ (-(1 / 2 : ℝ)) *
        (PolarCharts.chart (chartRadius a n) j (radialProjection w)).1,
       (PolarCharts.chart (chartRadius a n) j (radialProjection w)).2) := by
  rw [PolarCharts.chart_eq_localChart ha j hchart,
    PolarCharts.chart_eq_localChart (chartRadius_pos ha n) j (physical_chart_mem n j hchart)]
  exact PolarCharts.localChart_smul j (rpow_pos_of_pos (ChartScales.Q_pos n) _) _

/-- No angle choice or auxiliary coordinate is discarded by this identity. -/
theorem cylinderAt_physical_chart h n {a} (ha : 0 < a)
    j {w}
    (hchart : scaledRadial n w ∈ PolarCharts.chartDomain a j) :
    ActualSignedPhysicalData.cylinderAt a j (physicalLift h n w) =
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
        (ChartScales.nativeIndex h n)).map
          (PhysicalCurlCovariance.polarCoordinates (chartRadius a n) j w) := by
  have hb := chartRadius_pos ha n
  have hA := physical_chart_mem n j hchart
  have hv := ActualSignedPhysicalData.polarCoordinates_valid hb j hA
  have he := ActualSignedPhysicalData.polarCoordinates_backward hb j hA
  simpa [he] using ActualSignedPhysicalData.cylinderAt_physical_forward h n ha j
    (PhysicalCurlCovariance.polarCoordinates (chartRadius a n) j w) hv.1 hv.2.1 (show scaledRadial n
      ((PhysicalCurlCovariance.polarCoordinates (chartRadius a n) j w).1,
        CylindricalResidual.chart
          (PhysicalCurlCovariance.polarCoordinates (chartRadius a n) j w).2) ∈
        PolarCharts.chartDomain a j by rwa [he])

/-- This identity is global and needs no radius or time positivity premise. -/
theorem commonGraph_slow h n i d z :
    (PhysicalResidualTZ.swapCylinder
      ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) h i).map z)).1.2.1 =
      (graph h n d (z.1, CylindricalResidual.chart z.2)).2.1 := by
  rw [graph_slow]
  change
    (((PhysicalResidualBridge.commonGraph (ChartScales.Q n) h i).velocityScale *
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h i).radialScale *
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h i).epsilon) * (1 - z.1),
     ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) h i).radialScale *
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h i).epsilon) * z.2 2) = _
  rw [PhysicalResidualBridge.commonGraph_slowTimeScale (ChartScales.Q_pos n),
    PhysicalResidualBridge.commonGraph_axialScale (ChartScales.Q_pos n), rpow_neg_one]
  simp only [CylindricalResidual.chart, AxisymmetricResidual.pack_two]
  congr 1
  ring

theorem nativePoint_slow n d z :
    (ActualSignedPotentialCoherence.nativePoint n z).1.2.1 =
      (graph h n d (z.1, CylindricalResidual.chart z.2)).2.1 :=
  commonGraph_slow h n (CommonWindow.index h n) d z

theorem polarCoordinates_mem_physicalDomain n {a} (ha : 0 < a)
    j {w}
    (hchart : radialProjection w ∈ PolarCharts.chartDomain a j)
    (hw : w ∈ preterminal)
    (hq : physicalQ h w / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2) :
    PhysicalCurlCovariance.polarCoordinates a j w ∈
      ActualSignedPotentialCoherence.physicalDomain n := by
  have he := ActualSignedPhysicalData.polarCoordinates_backward ha j hchart
  apply (fun n z (hr : 0 < z.2 0)
      hw
      hq ↦ show z ∈ ActualSignedPotentialCoherence.physicalDomain n by
      refine ⟨hr, ?_⟩
      rw [nativePoint_slow n 0]
      exact (fun {h : ℝ} hh (hh1 : h < 1 / 2)
          (n d : ℕ) {w : SpaceTime} (hw : w ∈ preterminal)
          (hq : physicalQ h w / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2) ↦ show (graph h n d w).2.1 ∈ (ActualSignedGeometry.standardSlowRegion hh hh1).carrier by
          change 0 < (graph h n d w).2.1.1 ∧
            SimilarityCoordinates.coordinateQ (2 * h) (graph h n d w).2.1 ∈ Ioo (1 / 2 : ℝ) 2
          refine ⟨graph_time_pos h n d hw, ?_⟩
          rwa [graph_q_eq hh hh1 n d hw]) outgoing.data.h_pos outgoing.data.h_lt_half n 0 hw hq) n _ (ActualSignedPhysicalData.polarCoordinates_valid ha j hchart).1
  · rwa [he]
  · rwa [he]

theorem scaledChart_mem_physicalDomain n {a} (ha : 0 < a)
    j {w}
    (hchart : scaledRadial n w ∈ PolarCharts.chartDomain a j)
    (hw : w ∈ preterminal)
    (hq : physicalQ h w / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2) :
    PhysicalCurlCovariance.polarCoordinates (chartRadius a n) j w ∈
      ActualSignedPotentialCoherence.physicalDomain n := by grind [polarCoordinates_mem_physicalDomain, chartRadius_pos, physical_chart_mem]

end NavierStokes.ActualSignedPhysicalGeometry
