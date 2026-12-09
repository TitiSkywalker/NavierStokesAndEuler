module

public import NavierStokes.ActualSignedPotentialCoherence
public import NavierStokes.ActualPhysicalPrefixFields
public import NavierStokes.ActualSignedCommonDynamics
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.Tactics
public import NavierStokes.ActualSignedOutputBounds
open Complex

@[expose] public section

/-!
# The curl of the actual current signed potential

The native equation is proved from the actual signed tangency and cutoff
construction.  The weighted amplitude bound supplies its smooth extension
across the radial edges.  All physical statements use the current band.
-/

noncomputable section

namespace NavierStokes.CurrentSignedCurl

open Set Function Filter ProblemStatement HarmonicCalculus WeightedClasses
open CorrectionInitialization CorrectionInitialization.ActualPrimary
open ActualSignedCoherence ActualSignedPotentialCoherence
open scoped Topology ContDiff BigOperators

abbrev Point := ActualSignedCoherence.Point
abbrev FullPoint := ActualSignedCoherence.FullPoint

variable {B N0 : ℕ}

/-- The actual weighted raw-amplitude estimate; no curl equation is included. -/
abbrev AmplitudeBound (l : SignedLabel B N0) (u : CorrectionState.State Point) (α : ℝ) : Prop :=
  MemClass ActualSignedStageControls.fullStrip
    (fun n x => Real.sqrt (ActualSignedStageControls.fullStrip.zeta x) *
      ActualSignedStageControls.envelope l n x) α (copies l u).common.amplitude

/-- Primitive state regularity and actual mean residual bounds supply the
amplitude hypothesis used below, for the same current request and label. -/
theorem amplitudeBound_of_mean (l : SignedLabel B N0) (u : CorrectionState.State Point)
    α
    (H : MeanStateRegularity.PrimitiveData ActualInitialization.geometry.region
      ActualInitialization.geometry.patch.a ActualInitialization.geometry.patch.b (commonContext B) u)
    (hfixed : VariableGaugeMean.reconstructState ActualInitialization.geometry.gauge (commonContext B) u = u)
    (hθ : MeanClass ActualInitialization.geometry.strip α (u.thetaResidual (commonContext B)))
    (hz : MeanClass ActualInitialization.geometry.strip α (u.axialResidual (commonContext B))) :
    AmplitudeBound l u (α - 1 / 2) :=
  (ActualSignedOutputBounds.actual_common_bounds ActualInitialization.geometry rfl
    (commonContext B) u α H hfixed hθ hz).amplitude.each l

/-- Smoothness of the literal current potential on positive native radii. -/
theorem potential_smooth (l : SignedLabel B N0) u
    {α} (ha : AmplitudeBound l u α) n :
    ContDiffOn ℝ ∞ (potential l u n) ActualWaveRegularityData.positiveDomain := CurlClassBounds.vectorPotential_contDiffOn
    (ActualWaveRegularityData.positive_geometry l n)
    ((ActualSignedStageControls.parameters l).base.frequency n)
    (ActualWaveRegularityData.positive_phase l n)
    ((ActualWaveRegularityData.signed_raw_full_regular l (request B u) ha n).1.mono
      inter_subset_left)
    (fun _ hx => ActualPrimaryCoherence.piece_normal_ne standardRegion l.2 l.1 n hx.2)

attribute [local simp] normalDot

/-- The real current cylindrical curl is the stored exact signed block. -/
theorem native_curl (l : SignedLabel B N0) u
    {α} (ha : AmplitudeBound l u α) n {x : FullPoint}
    (hx : x ∈ ActualWaveRegularityData.positiveDomain) :
    CurlClassBounds.cylindricalCurl ((ActualSignedStageControls.parameters l).base.radius n)
      ((ActualSignedStageControls.directions B).radialField n)
      (fun _ => (ActualSignedStageControls.directions B).angular)
      ((ActualSignedStageControls.directions B).axialField ActualSignedStageControls.fullStrip n)
      (potential l u n) x =
    vectorMode ((ActualSignedStageControls.parameters l).base.frequency n)
      ((ActualSignedStageControls.parameters l).base.phase n)
      (((copies l u).commonCorrected ActualSignedStageControls.fullStrip
        (ActualSignedStageControls.directions B)).amplitude n) x := CurlClassBounds.cylindricalCurl_vectorPotential
    (ActualWaveRegularityData.positive_geometry l n)
    (chartCoefficients_frequency_pos l.2 l.1 n).ne'
    (ActualWaveRegularityData.positive_phase l n)
    ((ActualWaveRegularityData.signed_raw_full_regular l (request B u) ha n).1.mono
      inter_subset_left)
    (fun _ hy => ActualPrimaryCoherence.piece_normal_ne standardRegion l.2 l.1 n hy.2)
    (fun _ hy => (fun {x : FullPoint} (hx : x ∈ ActualWaveRegularityData.positiveDomain) ↦ show normalDot ((ActualSignedStageControls.parameters l).base.normal
   ActualSignedStageControls.fullStrip (ActualSignedStageControls.directions B) n x)
   ((copies l u).common.amplitude n x) = 0 by
        by_cases hr : ActualWaveRegularityData.radius x ∈
            Ioo (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal)
        · have hs : x ∈ ActualSignedStageControls.fullStrip.domain := by
            rw [ActualWaveRegularityData.strip_domain_eq]
            exact ⟨hx.1, hr⟩
          by_cases hk : ∃ k, x ∈ (ActualSignedStageControls.cells l).carrier n k
          · obtain ⟨k, hk⟩ := hk
            rw [((copies l u).common_amplitude_germ (ActualSignedStageControls.cells l)
              (ActualSignedStageControls.cutoff_support l) n hk).self_of_nhds]
            rcases ActualSignedOutputBounds.phaseCell_or_localized_zero (request B u) l n k hs with hc | hz
            · change normalDot _ (ActualSignedStageControls.cutoff l k n x •
                ((copies l u).raw k).amplitude n x) = 0
              rw [LocalizedCurlRealization.normalDot_real_smul]
              have ht : normalDot ((ActualSignedStageControls.parameters l).base.normal
                  ActualSignedStageControls.fullStrip (ActualSignedStageControls.directions B) n x)
                  (((copies l u).raw k).amplitude n x) = 0 :=
                (ActualSignedStageControls.raw_tangent_germ (request B u) hs hc).self_of_nhds
              rw [ht, mul_zero]
            · have ht : ((copies l u).localized k).amplitude n x = 0 := hz.1.self_of_nhds
              rw [ht]
              simp
          · rw [((copies l u).common_zero_germs (ActualSignedStageControls.cells l)
              (ActualSignedStageControls.cutoff_support l) (not_exists.1 hk)).1.self_of_nhds]
            simp
        · have ht : (copies l u).common.amplitude n x = 0 :=
            (ActualWaveRegularityData.signed_common_raw_zero_outside l (request B u) n hx.1 hr).1
          rw [ht]
          simp) hy) hx

/-- The actual current potential expressed in the selected Cartesian polar chart. -/
noncomputable def currentPotential (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) (a : ℝ) (i : PolarCharts.Index) : VelocityField :=
  PhysicalCurlCovariance.cartesianPotential a i (cylindricalPotential l u n)

theorem nativePoint_mem n {z}
    (hz : z ∈ ActualPhysicalPrefixFields.source n) :
    nativePoint n z ∈ ActualWaveRegularityData.positiveDomain :=
  ⟨⟨hz.2.1.1, mem_univ _⟩, hz.2.1.2, standardRegion.time_pos _ hz.2.1.1⟩

theorem cylindricalPotential_smoothAt (l : SignedLabel B N0)
    u {α} (ha : AmplitudeBound l u α)
    n {z} (hz : z ∈ ActualPhysicalPrefixFields.source n) :
    ContDiffAt ℝ ∞ (cylindricalPotential l u n) z :=
  (((potential_smooth l u ha n).contDiffAt
    (ActualWaveRegularityData.positiveDomain_open.mem_nhds (nativePoint_mem n hz))).comp z
      (nativePoint_smoothAt n z hz.1)).const_smul (ChartScales.Q n ^ (-h))

/-- Finite label sums use actual differentiable potentials before taking curl. -/
theorem currentPotential_sum_curl (s : Finset (SignedLabel B N0))
    u {α}
    (hamp : ∀ l ∈ s, AmplitudeBound l u α)
    n {a} (ha : 0 < a) i {qbig} {z}
    (hz : z ∈ ActualPhysicalPrefixFields.cartesianChartDomain qbig n a i) :
    SpatialCurl.spatialCurl (∑ l ∈ s, currentPotential l u n a i ·) z =
      ∑ l ∈ s, CyclePhysicalPrefixes.polarVelocityMap a i
        (CyclePhysicalPrefixes.velocityMap (ActualCycleResidualBounds.actualBandGraph n)
          (((ActualSignedStageControls.parameters l).exactBlock ActualInitialization.geometry.strip
            (request B u)).oscillation n)) z := by
  have currentPotential_smoothAt (l : SignedLabel B N0)
      (u : CorrectionState.State Point) {α : ℝ} (hamp : AmplitudeBound l u α)
      (n : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index)
      {qbig : ℝ} {z : SpaceTime}
      (hz : z ∈ ActualPhysicalPrefixFields.cartesianChartDomain qbig n a i) :
      ContDiffAt ℝ ∞ (currentPotential l u n a i) z := PhysicalCurlCovariance.cartesianPotential_smoothAt ha i
      (cylindricalPotential_smoothAt l u hamp n hz.2.2)
  rw [PhysicalParticularWave.spatialCurl_finset_sum s _ (fun l hl =>
    (currentPotential_smoothAt l u (hamp l hl) n ha i hz).differentiableAt (by simp))]
  exact Finset.sum_congr rfl (fun l hl => (fun l
      u {α : ℝ} hamp
      n {a : ℝ} (ha : 0 < a) i {qbig : ℝ} {z : SpaceTime}
      (hz : z ∈ ActualPhysicalPrefixFields.cartesianChartDomain qbig n a i) ↦ show SpatialCurl.spatialCurl (currentPotential l u n a i) z =
        CyclePhysicalPrefixes.polarVelocityMap a i
          (CyclePhysicalPrefixes.velocityMap (ActualCycleResidualBounds.actualBandGraph n)
            (((ActualSignedStageControls.parameters l).exactBlock ActualInitialization.geometry.strip
              (request B u)).oscillation n)) z by
      simpa [ActualMeanPotentialRealization.polarCoordinates_back ha i hz.2.1] using ((fun l
            u {α : ℝ} hamp
            n {a : ℝ} (ha : 0 < a) i {z : SpaceTime}
            (hc : z ∈ PhysicalCurlCovariance.validCylindrical a i)
            (hz : z ∈ ActualPhysicalPrefixFields.source n) ↦ show SpatialCurl.spatialCurl (currentPotential l u n a i)
                (z.1, CylindricalResidual.chart z.2) =
              CyclePhysicalPrefixes.polarVelocityMap a i
                (CyclePhysicalPrefixes.velocityMap (ActualCycleResidualBounds.actualBandGraph n)
                  (((ActualSignedStageControls.parameters l).exactBlock ActualInitialization.geometry.strip
                    (request B u)).oscillation n)) (z.1, CylindricalResidual.chart z.2) by
            let G := ActualCycleResidualBounds.actualBandGraph n
            have hx := nativePoint_mem n hz
            have hA := PhysicalCurlCovariance.cartesianPotential_forward_germ ha i
              (cylindricalPotential l u n) hc
            change _ = CylindricalResidual.frame
              (PhysicalCurlCovariance.polarInput a i (z.1, CylindricalResidual.chart z.2)).2
              (CyclePhysicalPrefixes.velocityMap G
                (((ActualSignedStageControls.parameters l).exactBlock ActualInitialization.geometry.strip
                  (request B u)).oscillation n)
                (PhysicalCurlCovariance.polarCoordinates a i (z.1, CylindricalResidual.chart z.2)))
            rw [PhysicalCurlCovariance.polarInput_forward ha i hc,
              PhysicalCurlCovariance.polarCoordinates_forward ha i hc]
            simpa [CylindricalResidual.frame_inverse'] using
              congrArg (CylindricalResidual.frame (z.2 1)) (show CylindricalResidual.frame (-(z.2 1))
                (SpatialCurl.spatialCurl (currentPotential l u n a i)
                  (z.1, CylindricalResidual.chart z.2)) =
                CyclePhysicalPrefixes.velocityMap G
                  (((ActualSignedStageControls.parameters l).exactBlock ActualInitialization.geometry.strip
                    (request B u)).oscillation n) z by
                  ext j
                  have ht := PhysicalCurlCovariance.ScaledGraph.physical_curl G (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _ : 0 < G.radialScale) hc.1 (show ∀ j, DifferentiableAt ℝ
                (fun y => potential l u n (PhysicalResidualTZ.swapCylinder y) j) (G.map z) by
                      intro j
                      exact (differentiableAt_pi.1 ((((potential_smooth l u hamp n).contDiffAt
                          (ActualWaveRegularityData.positiveDomain_open.mem_nhds hx)).comp (G.map z)
                        PhysicalResidualTZ.swapCylinder.contDiff.contDiffAt).differentiableAt (by simp))) j)
                    (ChartScales.Q n ^ (-h)) (show DifferentiableAt ℝ (currentPotential l u n a i)
                (z.1, CylindricalResidual.chart z.2) by
                        apply (PhysicalCurlCovariance.cartesianPotential_smoothAt ha i ?_).differentiableAt (by simp)
                        rw [PhysicalCurlCovariance.polarCoordinates_forward ha i hc]
                        exact cylindricalPotential_smoothAt l u hamp n hz) (by
                      simp [currentPotential, cylindricalPotential, rescaledPotential, nativePoint,
                        PhysicalCurlCovariance.ScaledGraph.realPotential,
                        G] at hA ⊢
                      exact hA) j
                  rw [(fun l u
                    n y ↦ show CurlClassBounds.cylindricalCurl PhysicalResidualBridge.ScaledGraph.radius
                      (ActualCycleResidualBounds.actualBandGraph n).radial
                      PhysicalResidualBridge.ScaledGraph.angular (ActualCycleResidualBounds.actualBandGraph n).axial
                      (fun x => potential l u n (PhysicalResidualTZ.swapCylinder x)) y =
                    CurlClassBounds.cylindricalCurl ((ActualSignedStageControls.parameters l).base.radius n)
                      ((ActualSignedStageControls.directions B).radialField n)
                      (fun _ => (ActualSignedStageControls.directions B).angular)
                      ((ActualSignedStageControls.directions B).axialField ActualSignedStageControls.fullStrip n)
                      (potential l u n) (PhysicalResidualTZ.swapCylinder y) by
                      have he := ActualPrimaryCoherence.cylindricalCurl_equiv
                        PhysicalResidualTZ.swapCylinder.toContinuousLinearEquiv one_ne_zero
                        (fun x => x.1.1) PhysicalResidualBridge.ScaledGraph.radius
                        ((PrimaryResidualClass.directions (commonContext B)).radialField n)
                        (fun _ => (PrimaryResidualClass.directions (commonContext B)).angular)
                        ((PrimaryResidualClass.directions (commonContext B)).axialField
                          ActualSignedStageControls.fullStrip n)
                        (ActualCycleResidualBounds.actualBandGraph n).radial
                        PhysicalResidualBridge.ScaledGraph.angular (ActualCycleResidualBounds.actualBandGraph n).axial
                        (fun _ => (one_mul _).symm)
                        (fun x => by
                          simp [one_smul]
                          exact ActualPrimaryCoherence.chart_radial_swap B n x)
                        (fun _ => rfl)
                        (fun x => by
                          simp [one_smul]
                          exact ActualPrimaryCoherence.chart_axial_swap B n standardRegion x)
                        1 (fun x => potential l u n (PhysicalResidualTZ.swapCylinder x))
                        (PhysicalResidualTZ.swapCylinder y)
                      simp [one_mul, one_smul] at he
                      exact he.symm) l u n] at ht
                  have hr := (fun l u
                    {α : ℝ} ha n {x : FullPoint}
                    (hx : x ∈ ActualWaveRegularityData.positiveDomain) j ↦ show (CurlClassBounds.cylindricalCurl ((ActualSignedStageControls.parameters l).base.radius n)
                      ((ActualSignedStageControls.directions B).radialField n)
                      (fun _ => (ActualSignedStageControls.directions B).angular)
                      ((ActualSignedStageControls.directions B).axialField ActualSignedStageControls.fullStrip n)
                      (potential l u n) x j).re =
                    ((ActualSignedStageControls.parameters l).exactBlock ActualInitialization.geometry.strip
                      (request B u)).oscillation n x j by
                      rw [native_curl l u ha n hx]
                      exact (congrFun (congrFun (congrFun
                          (ActualWaveRegularityData.signedAngles l ActualPrimaryBounds.strip
                            ActualInitialization.geometry.patch ActualInitialization.geometry.coord (commonContext B) u).block_eq_mode
                              n) x) j).symm) l u hamp n hx j
                  change (CurlClassBounds.cylindricalCurl _ _ _ _ (potential l u n)
                    (PhysicalResidualTZ.swapCylinder (G.map (z.1, z.2))) j).re = _ at hr
                  rw [hr] at ht
                  rw [show ChartScales.Q n ^ (-h) * G.radialScale = G.velocityScale from
                    PhysicalCurlCovariance.commonGraph_curlScale (ChartScales.Q_pos n) h (CommonWindow.index h n)] at ht
                  simp [CyclePhysicalPrefixes.velocityMap, LinearMap.coe_mk, AddHom.coe_mk,
                    PhysicalResidualTZ.velocityTZ, PhysicalResidualBridge.ScaledGraph.velocity_apply] at ht ⊢
                  exact ht)) l u hamp n ha i
          (ActualMeanPotentialRealization.polarCoordinates_valid ha i hz.2.1) hz.2.2)) l u (hamp l hl) n ha i hz)

theorem currentPotential_sum_curl_map (s : Finset (SignedLabel B N0))
    u {α}
    (hamp : ∀ l ∈ s, AmplitudeBound l u α)
    n {a} (ha : 0 < a) i {qbig} {z}
    (hz : z ∈ ActualPhysicalPrefixFields.cartesianChartDomain qbig n a i) :
    SpatialCurl.spatialCurl (∑ l ∈ s, currentPotential l u n a i ·) z =
      CyclePhysicalPrefixes.polarVelocityMap a i
        (CyclePhysicalPrefixes.velocityMap (ActualCycleResidualBounds.actualBandGraph n)
          (∑ l ∈ s, ((ActualSignedStageControls.parameters l).exactBlock
            ActualInitialization.geometry.strip (request B u)).oscillation n)) z := by
  simpa [map_sum, Finset.sum_apply] using
    currentPotential_sum_curl s u hamp n ha i hz

/-! ## Integer angular periodicity and independence of the inverse chart -/

theorem potential_periodic (l : SignedLabel B N0) (u : CorrectionState.State Point)
    n (x : Point) :
    Periodic (fun θ => potential l u n (x, θ)) (2 * Real.pi) := by
  let H := ActualWaveRegularityData.signedAngles l ActualPrimaryBounds.strip
    ActualInitialization.geometry.patch ActualInitialization.geometry.coord (commonContext B) u
  intro θ
  have he := PhysicalCurlCovariance.vectorPotential_fullTurn
    (Vθ := fun _ => (ActualSignedStageControls.directions B).angular)
    (Vz := (ActualSignedStageControls.directions B).axialField ActualSignedStageControls.fullStrip n)
    ((ActualSignedStageControls.parameters l).angularFrequency n)
    (H.radius n) (H.radial n) (by intro x t; rfl)
    (by intro x t; rfl) (H.phase n) ((copies l u).common_amplitude_invariant ((0 : Point), (1 : ℝ))
        (fun n k => H.cutoff k n) H.raw_invariant n) (H.frequency_slope n) (x, θ)
  simp [Prod.smul_mk, Prod.mk_add_mk,
    smul_zero, smul_eq_mul, mul_one, add_zero] at he
  exact he

theorem nativePoint_angle n t r θ z :
    nativePoint n (t, AxisymmetricResidual.pack r θ z) =
      ((nativePoint n (t, AxisymmetricResidual.pack r 0 z)).1, θ) := by simp [nativePoint, PhysicalResidualBridge.ScaledGraph.map, PhysicalResidualTZ.swapCylinder_apply, AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one, AxisymmetricResidual.pack_two]

theorem cylindricalPotential_periodic (l : SignedLabel B N0) (u : CorrectionState.State Point)
    n t r z :
    Periodic (fun θ => cylindricalPotential l u n
      (t, AxisymmetricResidual.pack r θ z)) (2 * Real.pi) := by
  intro θ
  simp [cylindricalPotential]
  rw [nativePoint_angle n t r (θ + 2 * Real.pi) z, nativePoint_angle n t r θ z]
  exact congrArg (ChartScales.Q n ^ (-h) • ·)
    (potential_periodic l u n _ θ)

/-- A periodic cylindrical field agrees in inverse charts with independently
chosen positive smoothing radii. -/
theorem cartesianPotential_overlap_radius {a b} (ha : 0 < a) (hb : 0 < b)
    i j F
    (hF : ∀ t r z, Periodic
      (fun θ => F (t, AxisymmetricResidual.pack r θ z)) (2 * Real.pi))
    {z} (hi : z ∈ ActualMeanPotentialRealization.cartesianDomain a i)
    (hj : z ∈ ActualMeanPotentialRealization.cartesianDomain b j) :
    PhysicalCurlCovariance.cartesianPotential a i F z =
      PhysicalCurlCovariance.cartesianPotential b j F z := by
  let f : PolarCharts.Plane → Space := fun p => CylindricalResidual.frame p.2
    (PhysicalCurlCovariance.realVector (F (z.1, AxisymmetricResidual.pack p.1 p.2 (z.2 2))))
  change f (PolarCharts.chart a i (PhysicalGraphBounds.radialProjection z)) =
    f (PolarCharts.chart b j (PhysicalGraphBounds.radialProjection z))
  rw [PolarCharts.chart_eq_localChart ha i hi, PolarCharts.chart_eq_localChart hb j hj]
  apply PolarCharts.localChart_periodic_agree f (fun r ↦ show Periodic (fun θ => f (r, θ)) (2 * Real.pi) by
      intro θ
      dsimp [f]
      rw [PhysicalCurlCovariance.frame_periodic θ]
      have he := hF z.1 r (z.2 2) θ
      dsimp at he
      rw [he]) i j
  · exact (div_pos ha (by norm_num : (0 : ℝ) < 4)).trans hi
  · exact (div_pos hb (by norm_num : (0 : ℝ) < 4)).trans hj

theorem currentPotential_overlap (l : SignedLabel B N0) u
    n {a b} (ha : 0 < a) (hb : 0 < b) i j
    {z} (hi : z ∈ ActualMeanPotentialRealization.cartesianDomain a i)
    (hj : z ∈ ActualMeanPotentialRealization.cartesianDomain b j) :
    currentPotential l u n a i z = currentPotential l u n b j z :=
  cartesianPotential_overlap_radius ha hb i j _ (cylindricalPotential_periodic l u n) hi hj

/-! ## The actual pressure mode -/

theorem pressureMode_eq_exact (l : SignedLabel B N0) (u : CorrectionState.State Point)
    n (x : FullPoint) :
    (pressureMode l u n x).re =
      ((ActualSignedStageControls.parameters l).exactBlock ActualInitialization.geometry.strip
        (request B u)).oscillatoryPressure n x := by
  let H := ActualWaveRegularityData.signedAngles l ActualPrimaryBounds.strip
    ActualInitialization.geometry.patch ActualInitialization.geometry.coord (commonContext B) u
  exact (congrFun (congrFun ((ActualSignedCommonDynamics.exact_represents (request B u) H.request l).2) n) x).symm

noncomputable def currentPressure (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) (a : ℝ) (i : PolarCharts.Index) : PressureField :=
  fun z => (cylindricalPressureMode l u n (PhysicalCurlCovariance.polarCoordinates a i z)).re

theorem currentPressure_eq (l : SignedLabel B N0) u
    n a i :
    currentPressure l u n a i =
      CyclePhysicalPrefixes.polarPressureMap a i
        (CyclePhysicalPrefixes.pressureMap (ActualCycleResidualBounds.actualBandGraph n)
          (((ActualSignedStageControls.parameters l).exactBlock ActualInitialization.geometry.strip
            (request B u)).oscillatoryPressure n)) := by
  funext z
  change ((ChartScales.Q n ^ (-(2 * CoordinateAlgebra.A h))) •
    pressureMode l u n (nativePoint n (PhysicalCurlCovariance.polarCoordinates a i z))).re =
    (ChartScales.Q n ^ (-CoordinateAlgebra.A h)) ^ 2 * _
  simp [real_smul, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero, pressureMode_eq_exact]
  congr 1
  rw [← Real.rpow_mul_natCast (ChartScales.Q_pos n).le]
  congr 1
  ring

theorem realCylindricalPressure_periodic (l : SignedLabel B N0)
    (u : CorrectionState.State Point) n t r z :
    Periodic (fun θ =>
      (cylindricalPressureMode l u n (t, AxisymmetricResidual.pack r θ z)).re)
      (2 * Real.pi) := by
  intro θ
  simp only [cylindricalPressureMode, rescaledPressureMode]
  rw [nativePoint_angle n t r (θ + 2 * Real.pi) z, nativePoint_angle n t r θ z]
  simp only [real_smul, mul_re, ofReal_im,
    zero_mul, sub_zero]
  exact congrArg (ChartScales.Q n ^ (-(2 * CoordinateAlgebra.A h)) * ·)
    ((fun x ↦ show Periodic (fun θ => (pressureMode l u n (x, θ)).re) (2 * Real.pi) by
        intro θ
        dsimp only
        rw [pressureMode_eq_exact, pressureMode_eq_exact]
        exact congrArg re (HarmonicFields.field_angular_periodic _ _ _ _ _ θ)) _ θ)

theorem polarScalar_overlap_radius {E} {a b} (ha : 0 < a) (hb : 0 < b)
    i j (F : SpaceTime → E)
    (hF : ∀ t r z, Periodic
      (fun θ => F (t, AxisymmetricResidual.pack r θ z)) (2 * Real.pi))
    {z} (hi : z ∈ ActualMeanPotentialRealization.cartesianDomain a i)
    (hj : z ∈ ActualMeanPotentialRealization.cartesianDomain b j) :
    F (PhysicalCurlCovariance.polarCoordinates a i z) =
      F (PhysicalCurlCovariance.polarCoordinates b j z) := by
  let f : PolarCharts.Plane → E := fun p => F (z.1, AxisymmetricResidual.pack p.1 p.2 (z.2 2))
  change f (PolarCharts.chart a i (PhysicalGraphBounds.radialProjection z)) =
    f (PolarCharts.chart b j (PhysicalGraphBounds.radialProjection z))
  rw [PolarCharts.chart_eq_localChart ha i hi, PolarCharts.chart_eq_localChart hb j hj]
  exact PolarCharts.localChart_periodic_agree f (hF z.1 · (z.2 2)) i j
    ((div_pos ha (by norm_num : (0 : ℝ) < 4)).trans hi)
    ((div_pos hb (by norm_num : (0 : ℝ) < 4)).trans hj)

theorem currentPressure_overlap (l : SignedLabel B N0) u
    n {a b} (ha : 0 < a) (hb : 0 < b) i j
    {z} (hi : z ∈ ActualMeanPotentialRealization.cartesianDomain a i)
    (hj : z ∈ ActualMeanPotentialRealization.cartesianDomain b j) :
    currentPressure l u n a i z = currentPressure l u n b j z :=
  polarScalar_overlap_radius ha hb i j (fun x => (cylindricalPressureMode l u n x).re)
    (realCylindricalPressure_periodic l u n) hi hj

end NavierStokes.CurrentSignedCurl
