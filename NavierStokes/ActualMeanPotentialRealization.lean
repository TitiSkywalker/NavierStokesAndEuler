module

public import NavierStokes.PhysicalMeanJetBounds
public import NavierStokes.CorrectionInitialization
public import NavierStokes.CyclePhysicalPrefixes
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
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
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Std.Data.DTreeMap.Internal.Operations
public import NavierStokes.OffplaneCorrectionExtensions
open Matrix

@[expose] public section

/-!
# Actual Cartesian curls of the mean stream potentials

The azimuthal potential carries the scale velocity/radialScale. Its genuine
Cartesian curl is the meridional stream pair in the same physical graph.
-/

noncomputable section

namespace NavierStokes.ActualMeanPotentialRealization

open Set Filter Function ProblemStatement HarmonicCalculus
open scoped ContDiff Topology BigOperators

abbrev Point := PhysicalResidualTZ.Lift
abbrev Cylinder := PhysicalResidualTZ.Cylinder
abbrev ScaledGraph := PhysicalResidualBridge.ScaledGraph

noncomputable def axial : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 1), 0)

noncomputable def chartPoint (G : ScaledGraph) (z : SpaceTime) : Point :=
  (PhysicalResidualTZ.graphMapTZ G z).1

noncomputable def meridional (G : ScaledGraph) (Ψ : Point → ℝ) (x : Cylinder) : Fin 3 → ℝ :=
  ![PressureStream.streamBeta (G.epsilon • axial) Ψ x.1, 0,
    PressureStream.streamGamma (PressureStream.physicalSpeed G.exponent G.frequency)
      ((0 : ℝ × ℝ), G.radialVector) Ψ x.1]

noncomputable def componentPotential (G : ScaledGraph) (Ψ : Point → ℝ) (z : SpaceTime) : Space :=
  AxisymmetricResidual.pack 0 ((G.velocityScale / G.radialScale) * Ψ (chartPoint G z)) 0

/-- The same local polar realization used by the physical cycle prefixes. -/
noncomputable def cartesianPotential (a : ℝ) (j : PolarCharts.Index)
    (G : ScaledGraph) (Ψ : Point → ℝ) : VelocityField :=
  CyclePhysicalPrefixes.polarVelocityMap a j (componentPotential G Ψ)

theorem chartPoint_smoothAt G {z}
    (hr : G.radialScale * z.2 0 ≠ 0) : ContDiffAt ℝ ∞ (chartPoint G) z :=
  PhysicalResidualTZ.swapSlow.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
    (G.map_smoothAt hr).fst

theorem chartPoint_fderiv G {z}
    (hr : G.radialScale * z.2 0 ≠ 0) w :
    fderiv ℝ (chartPoint G) z w = PhysicalResidualTZ.swapSlow ((fderiv ℝ G.map z w).1) := by
  change fderiv ℝ (PhysicalResidualTZ.swapSlow.toContinuousLinearEquiv ∘ fun p => (G.map p).1) z w = _
  rw [(PhysicalResidualTZ.swapSlow.toContinuousLinearEquiv.hasFDerivAt.comp z
      (((G.map_smoothAt hr).differentiableAt (by simp)).hasFDerivAt.fst)).fderiv]
  rfl

theorem scalar_radial G (hl : 0 < G.radialScale) {z}
    (hr : 0 < z.2 0) {Ψ} (hΨ : DifferentiableAt ℝ Ψ (chartPoint G z)) :
    along (LinearWaveResidual.spaceDirection 0)
      (fun p => (G.velocityScale / G.radialScale) * Ψ (chartPoint G p)) z =
      G.velocityScale * PressureStream.graphDr
        (PressureStream.physicalSpeed G.exponent G.frequency)
        ((0 : ℝ × ℝ), G.radialVector) Ψ (chartPoint G z) := by
  simpa [div_mul_cancel₀ _ hl.ne', along, PressureStream.graphDr] using (PhysicalResidualBridge.along_scaled_pull (G.velocityScale / G.radialScale) G.radialScale
       ((chartPoint_smoothAt G (mul_pos hl hr).ne').differentiableAt (by simp)) hΨ
       ((fun {z : SpaceTime}
      (hr : G.radialScale * z.2 0 ≠ 0) ↦ show fderiv ℝ (chartPoint G) z (LinearWaveResidual.spaceDirection 0 z) =
      G.radialScale • PressureStream.radialVector
      (PressureStream.physicalSpeed G.exponent G.frequency)
      ((0 : ℝ × ℝ), G.radialVector) (chartPoint G z) by
           rw [chartPoint_fderiv G hr, G.map_radial hr]
           have chartPoint_radius (G : ScaledGraph) (z : SpaceTime) :
               (chartPoint G z).1 = G.radialScale * z.2 0 := rfl
           ext <;> simp [PhysicalResidualBridge.ScaledGraph.radial, PhysicalResidualTZ.swapSlow_apply,
             PressureStream.radialVector, PressureStream.physicalSpeed, RadialPullback.radialJacobian,
             GraphCalculus.radialSpeed, chartPoint_radius, PhysicalResidualBridge.ScaledGraph.map,
             smul_eq_mul] <;> ring_nf <;> simp) (mul_pos hl hr).ne'))

theorem scalar_axial G (hl : 0 < G.radialScale) {z}
    (hr : 0 < z.2 0) {Ψ} (hΨ : DifferentiableAt ℝ Ψ (chartPoint G z)) :
    along (LinearWaveResidual.spaceDirection 2)
      (fun p => (G.velocityScale / G.radialScale) * Ψ (chartPoint G p)) z =
      G.velocityScale * PressureStream.graphDz (G.epsilon • axial) Ψ (chartPoint G z) := by
  simpa [div_mul_cancel₀ _ hl.ne', along, PressureStream.graphDz] using (PhysicalResidualBridge.along_scaled_pull
       (V := LinearWaveResidual.spaceDirection 2) (W := fun _ => ((0 : ℝ), G.epsilon • axial))
       (G.velocityScale / G.radialScale) G.radialScale
       ((chartPoint_smoothAt G (mul_pos hl hr).ne').differentiableAt (by simp)) hΨ
       ((fun {z : SpaceTime}
      (hr : G.radialScale * z.2 0 ≠ 0) ↦ show fderiv ℝ (chartPoint G) z (LinearWaveResidual.spaceDirection 2 z) =
      G.radialScale • ((0 : ℝ), G.epsilon • axial) by
           rw [chartPoint_fderiv G hr, G.map_axial hr]
           ext <;> simp [PhysicalResidualBridge.ScaledGraph.axial, PhysicalResidualTZ.swapSlow_apply,
             axial]) (mul_pos hl hr).ne'))

theorem componentPotential_smoothAt G {z}
    (hr : G.radialScale * z.2 0 ≠ 0) {Ψ}
    (hΨ : ContDiffAt ℝ ∞ Ψ (chartPoint G z)) :
    ContDiffAt ℝ ∞ (componentPotential G Ψ) z := by
  convert! (contDiffAt_const.mul (hΨ.comp z (chartPoint_smoothAt G hr)) : ContDiffAt ℝ ∞ (fun p => (G.velocityScale / G.radialScale) * Ψ (chartPoint G p)) z).smul (contDiffAt_const (c := coordinateVector 1)) using 1
  funext p
  simp [componentPotential, AxisymmetricResidual.pack]

theorem cartesianPotential_smoothAt {a} (ha : 0 < a) j
    (G : ScaledGraph) {Ψ} {w}
    (hr : G.radialScale * (PhysicalCurlCovariance.polarCoordinates a j w).2 0 ≠ 0)
    (hΨ : ContDiffAt ℝ ∞ Ψ (chartPoint G (PhysicalCurlCovariance.polarCoordinates a j w))) :
    ContDiffAt ℝ ∞ (cartesianPotential a j G Ψ) w := (CylindricalResidual.contDiff_frame.contDiffAt.comp w
    (PhysicalCurlCovariance.polarInput_smooth ha j).contDiffAt.snd).clm_apply
      ((componentPotential_smoothAt G hr hΨ).comp w
        (PhysicalCurlCovariance.polarCoordinates_smooth ha j).contDiffAt)

theorem polar_forward {a} (ha : 0 < a) j v
    {z} (hz : z ∈ PhysicalCurlCovariance.validCylindrical a j) :
    CyclePhysicalPrefixes.polarVelocityMap a j v (z.1, CylindricalResidual.chart z.2) =
      CylindricalResidual.frame (z.2 1) (v z) := by
  change CylindricalResidual.frame
    (PhysicalCurlCovariance.polarInput a j (z.1, CylindricalResidual.chart z.2)).2
    (v (PhysicalCurlCovariance.polarCoordinates a j (z.1, CylindricalResidual.chart z.2))) = _
  rw [PhysicalCurlCovariance.polarInput_forward ha j hz,
    PhysicalCurlCovariance.polarCoordinates_forward ha j hz]

theorem cartesianPotential_forward_germ {a} (ha : 0 < a) j
    G Ψ {z}
    (hz : z ∈ PhysicalCurlCovariance.validCylindrical a j) :
    (fun p => cartesianPotential a j G Ψ (p.1, CylindricalResidual.chart p.2)) =ᶠ[𝓝 z]
      (fun p => CylindricalResidual.frame (p.2 1) (componentPotential G Ψ p)) :=
  eventually_of_mem ((PhysicalCurlCovariance.validCylindrical_open a j).mem_nhds hz)
    (fun _ hp => polar_forward ha j _ hp)

attribute [local simp] meridional

/-- A value formula for the potential, differentiated by the real Cartesian
curl theorem, yields the actual meridional velocity. -/
theorem cartesianPotential_curl_forward {a} (ha : 0 < a) j
    G (hl : 0 < G.radialScale) {Ψ} {z}
    (hz : z ∈ PhysicalCurlCovariance.validCylindrical a j)
    (hΨ : ContDiffAt ℝ ∞ Ψ (chartPoint G z)) :
    SpatialCurl.spatialCurl (cartesianPotential a j G Ψ) (z.1, CylindricalResidual.chart z.2) =
      CyclePhysicalPrefixes.polarVelocityMap a j (CyclePhysicalPrefixes.velocityMap G (meridional G Ψ))
        (z.1, CylindricalResidual.chart z.2) := by
  have hA := (mul_pos hl hz.1).ne'
  rw [polar_forward ha j _ hz]
  simpa [CylindricalResidual.frame_inverse'] using
    congrArg (CylindricalResidual.frame (z.2 1)) (show CylindricalResidual.frame (-(z.2 1))
      (SpatialCurl.spatialCurl (cartesianPotential a j G Ψ) (z.1, CylindricalResidual.chart z.2)) =
      CyclePhysicalPrefixes.velocityMap G (meridional G Ψ) z by
        ext i
        rw [PhysicalCurlCovariance.curl_of_representation ((show ContDiffAt ℝ ∞ (cartesianPotential a j G Ψ) (z.1, CylindricalResidual.chart z.2) by
            apply cartesianPotential_smoothAt ha j G <;> rwa [PhysicalCurlCovariance.polarCoordinates_forward ha j hz]).differentiableAt (by simp))
          ((componentPotential_smoothAt G hA hΨ).differentiableAt (by simp)) hz.1.ne' (cartesianPotential_forward_germ ha j G Ψ hz) i,
          (fun G (hl : 0 < G.radialScale) {z : SpaceTime}
          (hr : 0 < z.2 0) {Ψ : Point → ℝ} (hΨ : DifferentiableAt ℝ Ψ (chartPoint G z)) i ↦ show PhysicalCurlCovariance.realCurl LinearWaveResidual.coordinateRadius
            (LinearWaveResidual.spaceDirection 0) (LinearWaveResidual.spaceDirection 1)
            (LinearWaveResidual.spaceDirection 2) (fun p i => componentPotential G Ψ p i) z i =
            G.velocityScale * meridional G Ψ (PhysicalResidualTZ.graphMapTZ G z) i by
              fin_cases i <;> simp [PhysicalCurlCovariance.realCurl, componentPotential,
                AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one, AxisymmetricResidual.pack_two,
                cons_val_zero, cons_val_one, cons_val_two, (fun k ↦ show along (LinearWaveResidual.spaceDirection k) (fun _ => (0 : ℝ)) z = 0 by simp [along]), (scalar_radial G hl hr hΨ), (scalar_axial G hl hr hΨ), PressureStream.streamBeta, PressureStream.streamGamma,
                PressureStream.divideRadius, mul_zero, zero_sub, sub_zero]
              · exact Or.inl rfl
              · rw [show (PhysicalResidualTZ.graphMapTZ G z).1.1 = G.radialScale * z.2 0 from rfl]
                change G.velocityScale * _ + (z.2 0)⁻¹ * ((G.velocityScale / G.radialScale) * Ψ (chartPoint G z)) = _
                field_simp [hl.ne', hr.ne']
                unfold chartPoint
                ring) G hl hz.1 (hΨ.differentiableAt (by simp))]
        simp [CyclePhysicalPrefixes.velocityMap, PhysicalResidualTZ.velocityTZ,
          PhysicalResidualBridge.ScaledGraph.velocity_apply, PhysicalResidualTZ.graphMapTZ])

/-! ## Ordinary Cartesian chart domains -/

noncomputable def cartesianDomain (a : ℝ) (j : PolarCharts.Index) : Set SpaceTime :=
  PhysicalGraphBounds.radialProjection ⁻¹' PolarCharts.chartDomain a j

theorem cartesianDomain_open a j : IsOpen (cartesianDomain a j) :=
  (PolarCharts.chartDomain_open a j).preimage PhysicalGraphBounds.radialProjection.continuous

theorem polarCoordinates_valid {a} (ha : 0 < a) j {w}
    (hw : w ∈ cartesianDomain a j) :
    PhysicalCurlCovariance.polarCoordinates a j w ∈ PhysicalCurlCovariance.validCylindrical a j := by
  have hc : PhysicalCurlCovariance.polarInput a j w =
      (PolarCharts.radius (PhysicalGraphBounds.radialProjection w),
        Real.arctan ((PolarCharts.rotate j (PhysicalGraphBounds.radialProjection w)).2 /
          (PolarCharts.rotate j (PhysicalGraphBounds.radialProjection w)).1) + PolarCharts.offset j) := by
    rw [PhysicalCurlCovariance.polarInput, PolarCharts.chart_eq_localChart ha j hw,
      PolarCharts.localChart_apply]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [PhysicalCurlCovariance.polarCoordinates, hc, AxisymmetricResidual.pack_zero] using (show 0 < PolarCharts.radius (PhysicalGraphBounds.radialProjection w) by
      rw [← PolarCharts.radius_rotate j]
      exact PolarCharts.radius_pos_of_fst_pos ((by positivity : 0 < a / 4).trans hw : 0 < (PolarCharts.rotate j (PhysicalGraphBounds.radialProjection w)).1))
  · simpa only [PhysicalCurlCovariance.polarCoordinates, hc, AxisymmetricResidual.pack_one,
      add_sub_cancel_right, mem_Ioo] using
      And.intro (Real.neg_pi_div_two_lt_arctan _) (Real.arctan_lt_pi_div_two _)
  · simp only [PhysicalCurlCovariance.polarCoordinates, AxisymmetricResidual.pack_zero,
      AxisymmetricResidual.pack_one, PhysicalCurlCovariance.polarInput, Prod.eta, (PolarCharts.polar_chart ha j hw)]
    exact hw

attribute [local simp] PhysicalGraphBounds.radialProjection_apply

attribute [local simp] CylindricalResidual.chart

theorem polarCoordinates_back {a} (ha : 0 < a) j {w}
    (hw : w ∈ cartesianDomain a j) :
    ((PhysicalCurlCovariance.polarCoordinates a j w).1,
      CylindricalResidual.chart (PhysicalCurlCovariance.polarCoordinates a j w).2) = w := by
  have hp := PolarCharts.polar_chart ha j hw
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i
    · simp_all [PhysicalCurlCovariance.polarCoordinates, AxisymmetricResidual.pack_zero, PhysicalCurlCovariance.polarInput, PolarCharts.polar]
    · grind [PhysicalCurlCovariance.polarCoordinates, CylindricalResidual.chart, AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one, PhysicalCurlCovariance.polarInput, PolarCharts.polar, PhysicalGraphBounds.radialProjection_apply]
    · simp [PhysicalCurlCovariance.polarCoordinates,
        AxisymmetricResidual.pack_two]

theorem cartesianPotential_curl {a} (ha : 0 < a) j
    G (hl : 0 < G.radialScale) {Ψ} {w}
    (hw : w ∈ cartesianDomain a j)
    (hΨ : ContDiffAt ℝ ∞ Ψ (chartPoint G (PhysicalCurlCovariance.polarCoordinates a j w))) :
    SpatialCurl.spatialCurl (cartesianPotential a j G Ψ) w =
      CyclePhysicalPrefixes.polarVelocityMap a j (CyclePhysicalPrefixes.velocityMap G (meridional G Ψ)) w := by grind [polarCoordinates_back ha j hw, polarCoordinates_back, cartesianPotential_curl_forward, polarCoordinates_valid]

/-! ## The actual variable-gauge temporal and rank fields -/

/-- Only literal chart coefficients are matched here; no derivative or curl
identity is part of this predicate. -/
structure GaugeMatches (g : VariableGaugeMean.GaugeData (ℝ × ℝ))
    (c : CorrectionState.Context Point) (G : ScaledGraph) (n : ℕ) : Prop where
  epsilon : c.operators.epsilon n = G.epsilon
  exponent : g.radial.exponent = G.exponent
  frequency : g.radial.frequency n = G.frequency
  radialVector : g.radial.radialDirection = G.radialVector

theorem similarityGauge_matches h a b hab index
    c n (hε : c.operators.epsilon n = ChartScales.Q n ^ h) :
    GaugeMatches (VariableGaugeMean.similarityGauge h (ChartScales.radialExponent h) a b 1 hab index)
      c (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (index n)) n := by
  refine ⟨hε, rfl, ?_, rfl⟩
  simp [VariableGaugeMean.similarityGauge, MeanChartCompatibility.radialFrequency,
    PhysicalResidualBridge.commonGraph]

attribute [local simp] CyclePhysicalPrefixes.meridionalComponents

theorem meridional_temporal g h
    index c (u : CorrectionState.State Point)
    G n (H : GaugeMatches g c G n) :
    meridional G (VariableGaugeMean.temporalPotential g h index c u n) =
      CyclePhysicalPrefixes.meridionalComponents
        (VariableGaugeMean.temporalIncrementState g h index axial c u) n := by
  funext x i
  fin_cases i <;> simp [
    VariableGaugeMean.temporalIncrementState, H.epsilon, H.exponent, H.frequency, H.radialVector]

theorem meridional_rank g (r : CorrectionState.RankData (ℝ × ℝ))
    c (u : CorrectionState.State Point)
    G n (H : GaugeMatches g c G n) :
    meridional G (VariableGaugeMean.rankPotential g r c u n) =
      CyclePhysicalPrefixes.meridionalComponents
        (VariableGaugeMean.rankIncrementState g r axial c u) n := by
  funext x i
  fin_cases i <;> simp [
    VariableGaugeMean.rankIncrementState, H.epsilon, H.exponent, H.frequency, H.radialVector]

/-! ## Identification with the coherent physical mean potential -/

theorem projection_forward (z : SpaceTime) :
    PhysicalGraphBounds.radialProjection (z.1, CylindricalResidual.chart z.2) =
      PolarCharts.polar (z.2 0, z.2 1) := by
  simp [PolarCharts.polar]

theorem radius_forward {z : SpaceTime} (hr : 0 < z.2 0) :
    PhysicalClassBounds.cartesianRadius
      (PhysicalGraphBounds.radialProjection (z.1, CylindricalResidual.chart z.2)) = z.2 0 := by
  change PolarCharts.radius (PhysicalGraphBounds.radialProjection (z.1, CylindricalResidual.chart z.2)) = _
  rw [projection_forward, PolarCharts.radius_polar, abs_of_pos hr]

theorem physicalPoint_forward h {z} (hr : 0 < z.2 0) :
    PhysicalMeanJetBounds.physicalPoint h (z.1, CylindricalResidual.chart z.2) =
      PhysicalResidualTZ.absoluteLiftTZ h z := by
  unfold PhysicalMeanJetBounds.physicalPoint
  rw [radius_forward hr, (show PhysicalGraphBounds.radialProfile (ChartScales.radialExponent h)
      (PhysicalGraphBounds.radialProjection (z.1, CylindricalResidual.chart z.2)) =
      (z.2 0) ^ ChartScales.radialExponent h • PhysicalGraphBounds.radialDirection by
      rw [PhysicalGraphBounds.radialProfile, PhysicalGraphBounds.radiusPower_eq]
      change (PhysicalClassBounds.cartesianRadius
        (PhysicalGraphBounds.radialProjection (z.1, CylindricalResidual.chart z.2))) ^ _ • _ = _
      rw [radius_forward hr])]
  simp [PhysicalResidualTZ.absoluteLiftTZ, PhysicalResidualBridge.absoluteLift,
    PhysicalResidualTZ.swapSlow_apply, CylindricalResidual.chart, AxisymmetricResidual.pack_two]

theorem physicalToChartTZ_eq h n k :
    PhysicalResidualTZ.physicalToChartTZ h n k = VariableGaugeMean.physicalToChartTZ h n k := by
  rfl

theorem chartPoint_eq_graph_forward h n d
    (hd : d ≤ ChartScales.nativeIndex h n) {z} (hr : 0 < z.2 0) :
    chartPoint (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
      (ChartScales.nativeIndex h n - d)) z =
      PhysicalMeanJetBounds.graph h n d (z.1, CylindricalResidual.chart z.2) := by
  rw [PhysicalMeanJetBounds.graph_eq_physicalToChartTZ h n d hd, physicalPoint_forward h hr]
  simpa [chartPoint, physicalToChartTZ_eq] using (congrArg Prod.fst (PhysicalResidualTZ.commonGraph_eq_physicalToChartTZ h n
      (ChartScales.nativeIndex h n - d) hr))

theorem chartPoint_eq_graph {a} (ha : 0 < a) j h
    n d (hd : d ≤ ChartScales.nativeIndex h n) {w}
    (hw : w ∈ cartesianDomain a j) :
    chartPoint (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
      (ChartScales.nativeIndex h n - d)) (PhysicalCurlCovariance.polarCoordinates a j w) =
      PhysicalMeanJetBounds.graph h n d w := by
  simpa only [polarCoordinates_back ha j hw] using (chartPoint_eq_graph_forward h n d hd (polarCoordinates_valid ha j hw).1)

theorem angularVector_forward {z : SpaceTime} (hr : 0 < z.2 0) :
    PhysicalMeanJetBounds.angularVector
      (PhysicalGraphBounds.radialProjection (z.1, CylindricalResidual.chart z.2)) =
      CylindricalResidual.frame (z.2 1) (coordinateVector 1) := by
  rw [PhysicalMeanJetBounds.angularVector, radius_forward hr]
  ext i
  fin_cases i <;> simp [
    CylindricalResidual.frame_apply, coordinateVector]
  · field_simp [hr.ne']
  · field_simp [hr.ne']

theorem bandAngularField_eq_cartesianPotential {a} (ha : 0 < a) j
    h n d (hd : d ≤ ChartScales.nativeIndex h n) (Ψ : Point → ℝ)
    {w} (hw : w ∈ cartesianDomain a j) :
    PhysicalMeanJetBounds.bandAngularField h n d (CoordinateAlgebra.A h - 1 / 2) Ψ w =
      cartesianPotential a j
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (ChartScales.nativeIndex h n - d)) Ψ w := by
  have hb := (fun h (n d : ℕ) (hd : d ≤ ChartScales.nativeIndex h n)
      Ψ {z : SpaceTime} (hr : 0 < z.2 0) ↦ show PhysicalMeanJetBounds.bandAngularField h n d (CoordinateAlgebra.A h - 1 / 2) Ψ
        (z.1, CylindricalResidual.chart z.2) =
        CylindricalResidual.frame (z.2 1) (componentPotential
          (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (ChartScales.nativeIndex h n - d)) Ψ z) by
      rw [PhysicalMeanJetBounds.bandAngularField, PhysicalMeanJetBounds.bandField,
        ← chartPoint_eq_graph_forward h n d hd hr, angularVector_forward hr,
        (fun k ↦ show ChartScales.Q n ^ (-(CoordinateAlgebra.A h - 1 / 2)) =
       (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h k).velocityScale /
       (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h k).radialScale by
            rw [PhysicalCurlCovariance.commonGraph_potentialScale (ChartScales.Q_pos n)]
            congr 1
            unfold CoordinateAlgebra.A
            ring) (ChartScales.nativeIndex h n - d)]
      simp [smul_eq_mul, componentPotential, AxisymmetricResidual.pack,
        zero_smul, zero_add, add_zero, map_smul]) h n d hd Ψ (polarCoordinates_valid ha j hw).1
  have hp := polar_forward ha j (componentPotential
    (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (ChartScales.nativeIndex h n - d)) Ψ)
    (polarCoordinates_valid ha j hw)
  rw [polarCoordinates_back ha j hw] at hb hp
  exact hb.trans hp.symm

theorem coherent_angularField_germ {a h} (ha : 0 < a) j
    {N Δ} {U : Set (ℝ × ℝ)}
    (D : PhysicalMeanJetBounds.CoherentFamily h (CoordinateAlgebra.A h - 1 / 2) N Δ U ℝ)
    (hU : IsOpen U) n (hn : N ≤ n) {w}
    (ht : w ∈ PhysicalWaveSum.preterminal) (hu : (PhysicalMeanJetBounds.graph h n (D.gap n) w).2.1 ∈ U)
    (hw : w ∈ cartesianDomain a j) :
    D.angularField =ᶠ[𝓝 w] cartesianPotential a j
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
        (ChartScales.nativeIndex h n - D.gap n)) (D.native n) := by
  apply (D.angularField_germ hU n hn ht hu).trans
  filter_upwards [(cartesianDomain_open a j).mem_nhds hw] with z hz
  exact bandAngularField_eq_cartesianPotential ha j h n (D.gap n) (D.gap_native n hn) (D.native n) hz

/-! ## Finite sums of the actual potentials -/

theorem cartesianPotential_add_curl {a} (ha : 0 < a) j
    G (hl : 0 < G.radialScale) Ψ Φ {w}
    (hw : w ∈ cartesianDomain a j)
    (hΨ : ContDiffAt ℝ ∞ Ψ (chartPoint G (PhysicalCurlCovariance.polarCoordinates a j w)))
    (hΦ : ContDiffAt ℝ ∞ Φ (chartPoint G (PhysicalCurlCovariance.polarCoordinates a j w))) :
    SpatialCurl.spatialCurl (cartesianPotential a j G Ψ + cartesianPotential a j G Φ) w =
      CyclePhysicalPrefixes.polarVelocityMap a j
        (CyclePhysicalPrefixes.velocityMap G (meridional G Ψ + meridional G Φ)) w := by
  have he := (fun {ι : Type} S
      {a : ℝ} (ha : 0 < a) j G
      (hl : 0 < G.radialScale) (Ψ : ι → Point → ℝ) {w : SpaceTime}
      (hw : w ∈ cartesianDomain a j)
      (hΨ : ∀ i ∈ S, ContDiffAt ℝ ∞ (Ψ i)
        (chartPoint G (PhysicalCurlCovariance.polarCoordinates a j w))) ↦ show SpatialCurl.spatialCurl (∑ i ∈ S, cartesianPotential a j G (Ψ i) ·) w =
        CyclePhysicalPrefixes.polarVelocityMap a j
          (CyclePhysicalPrefixes.velocityMap G (∑ i ∈ S, meridional G (Ψ i))) w by
      rw [PhysicalParticularWave.spatialCurl_finset_sum S _ (fun i hi =>
        (cartesianPotential_smoothAt ha j G
          (mul_pos hl (polarCoordinates_valid ha j hw).1).ne' (hΨ i hi)).differentiableAt (by simp))]
      simp [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl (fun i hi => cartesianPotential_curl ha j G hl hw (hΨ i hi))) (Finset.univ : Finset (Fin 2)) ha j G hl ![Ψ, Φ] hw
    (by
      intro i hi
      fin_cases i
      · exact hΨ
      · exact hΦ)
  simp [Fin.sum_univ_two, cons_val_zero, cons_val_one] at he ⊢
  exact he

theorem meridionalComponents_updated (m t : MeanIncrementBounds.Triple Point) n :
    CyclePhysicalPrefixes.meridionalComponents (MeanIncrementBounds.updated m t) n =
      CyclePhysicalPrefixes.meridionalComponents m n + CyclePhysicalPrefixes.meridionalComponents t n := by
  funext x i
  fin_cases i <;> simp [MeanIncrementBounds.updated]

open CorrectionState CorrectionStep

/-! ## The actual initialized mean -/

open CorrectionInitialization CorrectionInitialization.GaugeInitialization

theorem initializedBands_mean {ι}
    g r
    h index (c : Context Point)
    labels (pieces : ι → PrimaryPiece (Point × ℝ))
    (baseError : Oscillation Point) :
    (initializedBands g r h index axial c labels pieces baseError).mean =
      MeanIncrementBounds.updated
        (VariableGaugeMean.temporalIncrementState g h index axial c (primaryBands g c labels pieces baseError))
        (VariableGaugeMean.rankIncrementState g r axial c
          (temporalBands g h index axial c labels pieces baseError)) := by
  change MeanIncrementBounds.updated
    (MeanIncrementBounds.updated ⟨0, 0, 0⟩
      (VariableGaugeMean.temporalIncrementState g h index axial c (primaryBands g c labels pieces baseError)))
    (VariableGaugeMean.rankIncrementState g r axial c
      (temporalBands g h index axial c labels pieces baseError)) = _
  simp [MeanIncrementBounds.updated, zero_add]

/-! ## Finite prefixes of the literal iteration -/

end NavierStokes.ActualMeanPotentialRealization
