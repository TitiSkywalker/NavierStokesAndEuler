module

public import NavierStokes.GaugeExcludedBounds
public import NavierStokes.MovingMomentBounds
public import NavierStokes.GlobalBaseError
public import NavierStokes.SlowBaseEndpoint
public import NavierStokes.ActualInitialCoherence
public import NavierStokes.BandReindexedSignedMeanGain
public import NavierStokes.BaseRankPatch
public import NavierStokes.ExponentLedger
public import NavierStokes.HarmonicStructurePreservation
public import NavierStokes.LocalizedCurlRealization
public import NavierStokes.NativePrincipalEquations
public import NavierStokes.PhysicalClassBounds
public import NavierStokes.ActualPrimaryDynamics
public import NavierStokes.ActualInitialMean
public import NavierStokes.ActualPhaseJetBounds
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import NavierStokes.ActualBaseResidual
public import NavierStokes.ActualGaussianCoverage
public import NavierStokes.ActualPrimaryBounds
public import NavierStokes.ActualPrimaryCovariance
open Real

@[expose] public section

/-!
# Excluded errors of the actual initialized state

The base term is the normalized residual of the same fixed slow base.
The primary Gaussian and current gauge aliases are retained literally.
-/

noncomputable section

namespace NavierStokes.ActualInitialExcluded

open Set Filter Function WeightedClasses ProblemStatement
open scoped Topology ContDiff BigOperators

section BaseContinuation

theorem radialDivergence_contDiffAt {f : SimilarityProfile.PhysicalProfile}
    {p} (hf : ContDiffAt ℝ ∞ f p)
    (hs : 0 < p.2.1) k :
    ContDiffAt ℝ ∞ (LeadingStress.radialDivergence k f) p := by
  have hr : ContDiffAt ℝ ∞ (fun p =>
      sqrt (2 * p.2.1)) p :=
    (contDiffAt_const.mul contDiffAt_snd.fst).sqrt (by positivity)
  exact (hr.mul ((hf.fderiv_right (by simp)).clm_apply contDiffAt_const : ContDiffAt ℝ ∞ (SimilarityProfile.partialS f) p)).add ((contDiffAt_const.mul hf).div hr (by positivity))

noncomputable def continuationDomain (h : ℝ) : Set SpaceTime :=
  EndpointCoordinates.cartesianDomain h ∩ {z | 0 < AxisymmetricFields.radialEnergy z.2}

theorem continuationDomain_open h : IsOpen (continuationDomain h) :=
  (EndpointCoordinates.cartesianDomain_open h).inter
    (isOpen_lt continuous_const ((AxisymmetricFields.contDiff_radialEnergy (n := 0)).continuous.comp
      continuous_snd))

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld) (upper : ℝ) (B : ℕ)

/-- The original profiles and original scale schedule continued through
the regular endpoint coordinates. -/
noncomputable def baseErrorContinuation : SpaceTime → Space :=
  let a := FinalSlowBase.scales H v upper B
  let d := FinalSlowBase.coefficients H v
  fun z => navierStokesResidual
    (SlowBaseEndpoint.velocityExtension a F.data.h W.axis.normalization d)
    (SlowBaseEndpoint.pressureExtension a F.data.h W.axis.normalization d) z.1 z.2 -
      BaseResidual.stressForce
        (SlowBaseEndpoint.profileExtension a F.data.h (-CoordinateAlgebra.A F.data.h - 1 / 2)
          (SlowBorelBase.bundleComponent W.axis.normalization d 3))
        (SlowBaseEndpoint.profileExtension a F.data.h (-CoordinateAlgebra.A F.data.h - 1 / 2)
          (SlowBorelBase.bundleComponent W.axis.normalization d 4)) z

theorem baseErrorContinuation_smooth :
    ContDiffOn ℝ ∞ (baseErrorContinuation H v upper B) (continuationDomain F.data.h) := by
  have ha := FinalSlowBase.scales_strictMono H v upper B
  have hd := FinalSlowBase.coefficients_smooth H v
  have hu := SlowBaseEndpoint.velocityExtension_smoothOn ha F.data.h_pos F.data.h_lt_half
    hd W.axis.normalization
  have hp := SlowBaseEndpoint.pressureExtension_smoothOn ha F.data.h_pos F.data.h_lt_half
    hd W.axis.normalization
  have hA := ResidualRegularity.contDiffOn_residual (continuationDomain_open F.data.h)
    (hu.mono inter_subset_left) (hp.mono inter_subset_left)
  apply hA.sub
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  exact (fun {f g : SimilarityProfile.PhysicalProfile}
      {z : SpaceTime}
      (hf : ContDiffAt ℝ ∞ f (AxisymmetricFields.profilePoint z.1 z.2))
      (hg : ContDiffAt ℝ ∞ g (AxisymmetricFields.profilePoint z.1 z.2))
      (hr : 0 < AxisymmetricFields.radialEnergy z.2) ↦ show ContDiffAt ℝ ∞ (BaseResidual.stressForce f g) z by
      have hp := AxisymmetricFields.contDiff_profilePoint.contDiffAt (x := z) (n := ∞)
      have hR : ContDiffAt ℝ ∞ (fun z =>
          sqrt (2 * AxisymmetricFields.radialEnergy z.2)) z :=
        (contDiffAt_const.mul (AxisymmetricFields.contDiff_radialEnergy.contDiffAt.comp z
          contDiffAt_snd)).sqrt (by positivity)
      have hf' := (radialDivergence_contDiffAt hf hr 2).comp z hp
      have hg' := (radialDivergence_contDiffAt hg hr 1).comp z hp
      have hx (i : Fin 3) : ContDiffAt ℝ ∞ (fun z => z.2 i) z :=
        (AxisymmetricFields.projection i).contDiff.contDiffAt.comp z contDiffAt_snd
      exact (((hx 1).div hR (by positivity)).mul hf').smul contDiffAt_const |>.add
        (((((hx 0).neg).div hR (by positivity)).mul hf').smul contDiffAt_const) |>.add
          (hg'.neg.smul contDiffAt_const))
    (SlowBaseEndpoint.profileExtension_smoothAt ha F.data.h_pos F.data.h_lt_half
      (SlowBorelBase.bundleComponent_smooth hd W.axis.normalization 3) _ hz.1)
    (SlowBaseEndpoint.profileExtension_smoothAt ha F.data.h_pos F.data.h_lt_half
      (SlowBorelBase.bundleComponent_smooth hd W.axis.normalization 4) _ hz.1) hz.2

theorem baseErrorContinuation_eq {z} (hz : z.1 < 1) :
    baseErrorContinuation H v upper B z = FinalSlowBase.error H v upper B z := by
  have hu := SlowBaseEndpoint.velocityExtension_eventuallyEq
    (FinalSlowBase.scales H v upper B) F.data.h_pos F.data.h_lt_half W.axis.normalization
    (FinalSlowBase.coefficients H v) hz
  have hp := SlowBaseEndpoint.pressureExtension_eventuallyEq
    (FinalSlowBase.scales H v upper B) F.data.h_pos F.data.h_lt_half W.axis.normalization
    (FinalSlowBase.coefficients H v) hz
  have hA := ResidualRegularity.residual_congr hu hp
  exact congrArg₂ (· - ·) hA ((fun {f g f' g' : SimilarityProfile.PhysicalProfile}
      {z : SpaceTime}
      (hf : f =ᶠ[𝓝 (AxisymmetricFields.profilePoint z.1 z.2)] f')
      (hg : g =ᶠ[𝓝 (AxisymmetricFields.profilePoint z.1 z.2)] g') ↦ show BaseResidual.stressForce f g z = BaseResidual.stressForce f' g' z by
      simp [BaseResidual.stressForce, SlowResidualMatching.tangentialStressForce,
        LeadingStress.radialDivergence, SimilarityProfile.partialS,
        hf.self_of_nhds, hg.self_of_nhds, hf.fderiv_eq, hg.fderiv_eq]) (SlowBaseEndpoint.profileExtension_eventuallyEq
            (FinalSlowBase.scales H v upper B) F.data.h_pos F.data.h_lt_half
            (-CoordinateAlgebra.A F.data.h - 1 / 2)
            (SlowBorelBase.bundleComponent W.axis.normalization (FinalSlowBase.coefficients H v) 3)
            (p := AxisymmetricFields.profilePoint z.1 z.2) hz) (SlowBaseEndpoint.profileExtension_eventuallyEq
            (FinalSlowBase.scales H v upper B) F.data.h_pos F.data.h_lt_half
            (-CoordinateAlgebra.A F.data.h - 1 / 2)
            (SlowBorelBase.bundleComponent W.axis.normalization (FinalSlowBase.coefficients H v) 4)
            (p := AxisymmetricFields.profilePoint z.1 z.2) hz))

theorem baseErrorContinuation_germ {z} (hz : z.1 < 1) :
    baseErrorContinuation H v upper B =ᶠ[𝓝 z] FinalSlowBase.error H v upper B := by
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with y hy
  exact baseErrorContinuation_eq H v upper B hy

end BaseContinuation

section CompactNativeGeometry

abbrev Slow := PhaseCalculus.Slow

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
  (U : LocalSignedRequest.SlowRegion (2 * F.data.h))

/-- A compact closed set containing the native slow region. Its last
inequality retains separation from the simultaneous time/axial origin. -/
noncomputable def closedSlowSet : Set Slow :=
  Metric.closedBall 0 (BaseContextAssembly.geometryBound W U) ∩
    {p | BaseContextAssembly.geometryRadius W U ≤ p.1 ∧ 0 ≤ p.2.2 ∧
      U.qlo ≤ p.2.2 + p.2.1 ^ 2 * (max 1 U.qhi) ^ (2 * F.data.h)}

theorem closedSlowSet_compact : IsCompact (closedSlowSet W U) := by
  apply (isCompact_closedBall _ _).inter_right
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd.snd).inter
      (isClosed_le continuous_const
        (continuous_snd.snd.add ((continuous_snd.fst.pow 2).mul continuous_const))))

theorem slowCarrier_subset_closedSlowSet :
    BaseContextAssembly.slowCarrier W U ⊆ closedSlowSet W U := by
  intro p hp
  have hg := BaseContextAssembly.native_geometry W U ℕ
  have hT := hg.time 0 p hp
  have hq := U.q_mem (p.2.2, p.2.1)
    ((BaseContextAssembly.nativeStrip_mem W U _).1 hp).1
  have hs := SimilarityCoordinates.coordinateQ_spec U.coord_pos U.coord_lt_one
    (p := (p.2.2, p.2.1)) hT
  have hA := rpow_le_rpow hs.1.le (hq.2.trans (le_max_right (1 : ℝ) U.qhi))
    U.coord_pos.le
  refine ⟨?_, hg.radius 0 p hp, hT.le, ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hg.bounded 0 p hp
  · have hm := mul_le_mul_of_nonneg_left hA (sq_nonneg p.2.1)
    dsimp [SimilarityCoordinates.forwardScalar] at hs
    linarith [hq.1, hs.2]

theorem closedSlowSet_radius {p} (hp : p ∈ closedSlowSet W U) : 0 < p.1 :=
  (BaseContextAssembly.geometryRadius_pos W U).trans_le hp.2.1

theorem closedSlowSet_axial_ne {p} (hp : p ∈ closedSlowSet W U)
    (hT : p.2.2 = 0) : p.2.1 ≠ 0 := by
  intro hz
  have hA := hp.2.2.2
  rw [hT, hz, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at hA
  exact (not_le_of_gt U.qlo_pos) hA

noncomputable def bandLinear (h Q : ℝ) : Slow →L[ℝ] SpaceTime :=
  ((-Q) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    (AxisymmetricResidual.packDerivative
      ((sqrt Q) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) 0
      ((Q ^ CoordinateAlgebra.D h) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem bandPoint_affine h Q (p : Slow) :
    BaseChartJets.bandPoint h Q p = bandLinear h Q p + (1, 0) := by
  apply Prod.ext
  · change 1 - Q * p.2.2 = -Q * p.2.2 + 1
    ring
  · ext i
    fin_cases i <;> simp [BaseChartJets.bandPoint, bandLinear, AxisymmetricResidual.packDerivative, coordinateVector]

theorem bandPoint_smooth h Q : ContDiff ℝ ∞ (BaseChartJets.bandPoint h Q) := by
  rw [(funext (bandPoint_affine h Q) : BaseChartJets.bandPoint h Q = fun p => bandLinear h Q p + (1, 0))]
  exact (bandLinear h Q).contDiff.add contDiff_const

theorem bandPoint_closed_mem {Q} (hQ : 0 < Q) {p}
    (hp : p ∈ closedSlowSet W U) :
    BaseChartJets.bandPoint F.data.h Q p ∈ continuationDomain F.data.h := by
  have hr := closedSlowSet_radius W U hp
  constructor
  · rcases eq_or_lt_of_le hp.2.2.1 with hT | hT
    · have hz : (BaseChartJets.bandPoint F.data.h Q p).2 2 ≠ 0 := by
          change Q ^ CoordinateAlgebra.D F.data.h * p.2.1 ≠ 0
          exact mul_ne_zero (rpow_pos_of_pos hQ _).ne'
            (closedSlowSet_axial_ne W U hp hT.symm)
      rw [← Prod.eta (BaseChartJets.bandPoint F.data.h Q p), (show (BaseChartJets.bandPoint F.data.h Q p).1 = 1 by simp [BaseChartJets.bandPoint, ← hT, mul_zero, sub_zero])]
      exact EndpointCoordinates.cartesian_endpoint_mem F.data.h_pos F.data.h_lt_half hz
    · exact EndpointCoordinates.past_mem_domain F.data.h_pos F.data.h_lt_half
          (BaseChartJets.bandPoint_time (h := F.data.h) hQ hT)
  · change 0 < ((sqrt Q * p.1) ^ 2 + 0 ^ 2) / 2
    have hh : 0 < sqrt Q * p.1 := mul_pos (sqrt_pos.2 hQ) hr
    positivity

end CompactNativeGeometry

section PhysicalBaseJets

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
  (U : LocalSignedRequest.SlowRegion (2 * F.data.h))

theorem bandLinear_bound {h Q} (hQ : 0 < Q) (hQone : Q ≤ 1)
    (hD : 0 ≤ CoordinateAlgebra.D h) : ‖bandLinear h Q‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  have hs : 0 ≤ sqrt Q := sqrt_nonneg Q
  have hB : sqrt Q ≤ 1 := sqrt_le_one.2 hQone
  have hd : 0 ≤ Q ^ CoordinateAlgebra.D h := rpow_nonneg hQ.le _
  have hA : Q ^ CoordinateAlgebra.D h ≤ 1 := rpow_le_one hQ.le hQone hD
  have hT : |Q * p.2.2| ≤ ‖p‖ := by
    rw [abs_mul, abs_of_pos hQ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hQone).trans
      ((norm_snd_le p.2).trans (norm_snd_le p))
  have hR : |sqrt Q * p.1| ≤ ‖p‖ := by
    rw [abs_mul, abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hB).trans (norm_fst_le p)
  have hZ : |Q ^ CoordinateAlgebra.D h * p.2.1| ≤ ‖p‖ := by
    rw [abs_mul, abs_of_nonneg hd]
    exact (mul_le_of_le_one_left (abs_nonneg _) hA).trans
      ((norm_fst_le p.2).trans (norm_snd_le p))
  change max ‖-Q * p.2.2‖ ‖AxisymmetricResidual.pack
    (sqrt Q * p.1) 0 (Q ^ CoordinateAlgebra.D h * p.2.1)‖ ≤ _
  apply max_le
  · grind [norm_eq_abs, abs_mul, norm_nonneg]
  · grind [AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one, AxisymmetricResidual.pack_two, abs_zero, add_zero, PhaseEstimates.vec3_norm_le_sum, norm_nonneg]

theorem Q_tendsto_zero : Tendsto ChartScales.Q atTop (𝓝 0) := by
  simpa [ChartScales.epsilon, rpow_zero, rpow_one, one_mul] using
    ChartScales.slow_power_epsilon_tendsto_zero (h := 1) (by norm_num) 0 1 (by norm_num)

noncomputable def nativeApproachFilter : Filter SpaceTime :=
  map (fun p : ℕ × Slow => BaseChartJets.bandPoint F.data.h (ChartScales.Q p.1) p.2)
    (atTop ×ˢ 𝓟 (BaseContextAssembly.slowCarrier W U))

theorem nativeApproach_q_bound {n} {p : Slow}
    (hp : p ∈ BaseContextAssembly.slowCarrier W U) :
    0 < (SlowBorelBase.cartesianChart F.data.h
      (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)).1 ∧
    (SlowBorelBase.cartesianChart F.data.h
      (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)).1 ≤ ChartScales.Q n * U.qhi := by
  have ht := (BaseContextAssembly.native_geometry W U ℕ).time 0 p hp
  rw [BaseChartJets.bandPoint_chart F.data.h_pos F.data.h_lt_half (ChartScales.Q_pos n) ht]
  have hq := U.q_mem (p.2.2, p.2.1)
    ((BaseContextAssembly.nativeStrip_mem W U _).1 hp).1
  have he : (BaseChartJets.normalizedCoordinates F.data.h p).1 =
      SimilarityCoordinates.coordinateQ (2 * F.data.h) (p.2.2, p.2.1) := by
    rw [BaseChartJets.normalizedCoordinates_eq]
    rfl
  change 0 < ChartScales.Q n * (BaseChartJets.normalizedCoordinates F.data.h p).1 ∧
    ChartScales.Q n * (BaseChartJets.normalizedCoordinates F.data.h p).1 ≤ ChartScales.Q n * U.qhi
  rw [he]
  constructor
  · exact mul_pos (ChartScales.Q_pos n) (U.qlo_pos.trans_le hq.1)
  · exact mul_le_mul_of_nonneg_left hq.2 (ChartScales.Q_pos n).le

noncomputable def nativeApproach : BaseResidual.PhysicalApproach
    (nativeApproachFilter W U) F.data.h 0
      (NominalConeAssembly.activeRight W) where
  carrier := Metric.closedBall 0 (1 + 4 * BaseContextAssembly.geometryBound W U)
  compact := isCompact_closedBall _ _
  in_carrier := by
    rw [nativeApproachFilter, eventually_map, eventually_prod_principal_iff]
    exact Eventually.of_forall (fun n p hp => by
      rw [Metric.mem_closedBall, dist_zero_right, bandPoint_affine]
      have hD : 0 ≤ CoordinateAlgebra.D F.data.h := by
        unfold CoordinateAlgebra.D; linarith [F.data.h_lt_half]
      have hb := (bandLinear_bound (ChartScales.Q_pos n) (ChartScales.Q_le_one n) hD)
      have hn := (BaseContextAssembly.native_geometry W U ℕ).bounded 0 p hp
      have he := (bandLinear F.data.h (ChartScales.Q n)).le_opNorm p
      calc
        _ ≤ ‖bandLinear F.data.h (ChartScales.Q n) p‖ + ‖((1 : ℝ), (0 : Space))‖ := norm_add_le _ _
        _ ≤ 4 * ‖p‖ + 1 := by
          have hx := he.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg p))
          simpa using add_le_add_left hx 1
        _ ≤ _ := by linarith)
  past := by
    rw [nativeApproachFilter, eventually_map, eventually_prod_principal_iff]
    exact Eventually.of_forall (fun n p hp =>
      BaseChartJets.bandPoint_time (h := F.data.h) (ChartScales.Q_pos n)
        ((BaseContextAssembly.native_geometry W U ℕ).time 0 p hp))
  radial := by
    rw [nativeApproachFilter, eventually_map, eventually_prod_principal_iff]
    exact Eventually.of_forall (fun n p hp => by
      rw [BaseChartJets.bandPoint_chart F.data.h_pos F.data.h_lt_half (ChartScales.Q_pos n)
        ((BaseContextAssembly.native_geometry W U ℕ).time 0 p hp)]
      exact ⟨(NominalConeAssembly.activeLeft_pos W).le.trans
          ((BaseContextAssembly.native_geometry W U ℕ).x_range 0 p hp).1.le,
        ((BaseContextAssembly.native_geometry W U ℕ).x_range 0 p hp).2.le⟩)
  scale := by
    rw [nativeApproachFilter, tendsto_map'_iff]
    have hupper : Tendsto (fun p => ChartScales.Q p.1 * U.qhi)
        (atTop ×ˢ 𝓟 (BaseContextAssembly.slowCarrier W U)) (𝓝 0) := by
      simpa [zero_mul, comp_def] using (Q_tendsto_zero.mul_const U.qhi).comp tendsto_fst
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · rw [eventually_prod_principal_iff]
      exact Eventually.of_forall (fun n p hp => (nativeApproach_q_bound W U hp).1.le)
    · rw [eventually_prod_principal_iff]
      exact Eventually.of_forall (fun n p hp => (nativeApproach_q_bound W U hp).2)

variable (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld) (upper : ℝ) (B : ℕ)

theorem physical_error_eventual m (r : ℝ) (hr : 0 ≤ r) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ p ∈ BaseContextAssembly.slowCarrier W U,
      ‖iteratedFDeriv ℝ m (FinalSlowBase.error H v upper B)
        (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)‖ ≤ C * ChartScales.Q n ^ r := by
  obtain ⟨C, hC, hb⟩ := FinalSlowBase.error_jetRate H v upper B (nativeApproach W U)
    (le_max_right _ _) m r hr
  rw [nativeApproachFilter, eventually_map, eventually_prod_principal_iff] at hb
  refine ⟨C * (max 1 U.qhi) ^ r, mul_nonneg hC (rpow_nonneg (le_max_left _ _ |>.trans' zero_le_one) _), ?_⟩
  filter_upwards [hb] with n hn
  intro p hp
  have hq := nativeApproach_q_bound W U (n := n) hp
  calc
    _ ≤ C * (SlowBorelBase.cartesianChart F.data.h
        (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)).1 ^ r := hn p hp
    _ ≤ C * (ChartScales.Q n * max 1 U.qhi) ^ r :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow hq.1.le (hq.2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (ChartScales.Q_pos n).le) : (SlowBorelBase.cartesianChart F.data.h (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)).1 ≤ ChartScales.Q n * max 1 U.qhi) hr) hC
    _ = _ := by rw [mul_rpow (ChartScales.Q_pos n).le (by positivity)]; ring

/-- Fixed bands include the nonzero-axial terminal boundary. Their
compact bound comes from the actual continuation, not an open-past box. -/
theorem physical_error_fixed n m :
    ∃ C, 1 ≤ C ∧ ∀ p ∈ BaseContextAssembly.slowCarrier W U,
      ‖iteratedFDeriv ℝ m (FinalSlowBase.error H v upper B)
        (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)‖ ≤ C := by
  let K := BaseChartJets.bandPoint F.data.h (ChartScales.Q n) '' closedSlowSet W U
  have hKU : K ⊆ continuationDomain F.data.h := by
    rintro _ ⟨p, hp, rfl⟩
    exact bandPoint_closed_mem W U (ChartScales.Q_pos n) hp
  obtain ⟨C, hC, hb⟩ := PhaseJetBounds.compact_jet_bound (continuationDomain_open F.data.h)
    (baseErrorContinuation_smooth H v upper B) ((closedSlowSet_compact W U).image (bandPoint_smooth _ _).continuous : IsCompact K) hKU m
  refine ⟨C, hC, fun p hp => ?_⟩
  have he := SolenoidalDiagonal.iteratedFDeriv_eventuallyEq
    (baseErrorContinuation_germ H v upper B
      (BaseChartJets.bandPoint_time (h := F.data.h) (ChartScales.Q_pos n)
        ((BaseContextAssembly.native_geometry W U ℕ).time 0 p hp))) m
  rw [← he.self_of_nhds]
  exact hb m le_rfl _ ⟨p, slowCarrier_subset_closedSlowSet W U hp, rfl⟩

theorem physical_error_jet_bound m (r : ℝ) (hr : 0 ≤ r) :
    ∃ C, 0 ≤ C ∧ ∀ n p, p ∈ BaseContextAssembly.slowCarrier W U →
      ‖iteratedFDeriv ℝ m (FinalSlowBase.error H v upper B)
        (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)‖ ≤ C * ChartScales.Q n ^ r := by
  obtain ⟨C, hC, hb⟩ := physical_error_eventual W U H v upper B m r hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  choose A hA hAb using fun n => physical_error_fixed W U H v upper B n m
  let D := ∑ n ∈ Finset.range N, A n / ChartScales.Q n ^ r
  have hB (n : ℕ) : 0 ≤ A n / ChartScales.Q n ^ r :=
    div_nonneg (zero_le_one.trans (hA n)) (rpow_pos_of_pos (ChartScales.Q_pos n) _).le
  have hD : 0 ≤ D := Finset.sum_nonneg (fun n _ => hB n)
  refine ⟨C + D, add_nonneg hC hD, fun n p hp => ?_⟩
  have hq : 0 < ChartScales.Q n ^ r := rpow_pos_of_pos (ChartScales.Q_pos n) _
  by_cases hn : N ≤ n
  · exact (hN n hn p hp).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hq.le)
  · have hAn : A n / ChartScales.Q n ^ r ≤ D :=
      Finset.single_le_sum (fun k _ => hB k) (Finset.mem_range.2 (lt_of_not_ge hn))
    have hm := mul_le_mul_of_nonneg_right (hAn.trans (le_add_of_nonneg_left hC)) hq.le
    rw [div_mul_cancel₀ _ hq.ne'] at hm
    exact (hAb n p hp).trans hm

theorem physical_error_prefix_bound m (r : ℝ) (hr : 0 ≤ r) :
    ∃ C, 0 ≤ C ∧ ∀ n p, p ∈ BaseContextAssembly.slowCarrier W U → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (FinalSlowBase.error H v upper B)
        (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)‖ ≤ C * ChartScales.Q n ^ r := by
  choose A hA hAb using fun j => physical_error_jet_bound W U H v upper B j r hr
  refine ⟨∑ j ∈ Finset.range (m + 1), A j, Finset.sum_nonneg (fun j _ => hA j), ?_⟩
  intro n p hp j hj
  exact (hAb j n p hp).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ => hA k) (Finset.mem_range.2 (by omega)))
      (rpow_pos_of_pos (ChartScales.Q_pos n) _).le)

end PhysicalBaseJets

section NormalizedBase

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld) (upper : ℝ) (B : ℕ)
  (U : LocalSignedRequest.SlowRegion (2 * F.data.h))

noncomputable def normalizedBase (n : ℕ) (p : Slow) : Space :=
  ChartScales.Q n ^ (2 * CoordinateAlgebra.A F.data.h + 1 / 2) •
    FinalSlowBase.error H v upper B (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)

theorem normalizedBase_smooth n :
    ContDiffOn ℝ ∞ (normalizedBase H v upper B n) (BaseContextAssembly.slowCarrier W U) := by
  apply contDiffOn_const.fun_smul
  apply (FinalSlowBase.error_smooth H v upper B).comp (bandPoint_smooth _ _).contDiffOn
  intro p hp
  exact ⟨BaseChartJets.bandPoint_time (h := F.data.h) (ChartScales.Q_pos n)
    ((BaseContextAssembly.native_geometry W U ℕ).time 0 p hp), mem_univ _⟩

theorem normalizedBase_prefix (alpha : ℝ) m :
    ∃ C, 0 ≤ C ∧ ∀ n p, p ∈ BaseContextAssembly.slowCarrier W U → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (normalizedBase H v upper B n) p‖ ≤
        C * ChartScales.epsilon F.data.h n ^ alpha := by
  let a := 2 * CoordinateAlgebra.A F.data.h + 1 / 2
  let r := max 0 (F.data.h * alpha - a)
  have hr : 0 ≤ r := le_max_left _ _
  have hE : F.data.h * alpha ≤ a + r := by grind [le_max_right]
  obtain ⟨C, hC, hb⟩ := physical_error_prefix_bound W U H v upper B m r hr
  refine ⟨C * 4 ^ m, mul_nonneg hC (by positivity), fun n p hp j hj => ?_⟩
  have ht := (BaseContextAssembly.native_geometry W U ℕ).time 0 p hp
  have he : ContDiffAt ℝ ∞
      (fun p => FinalSlowBase.error H v upper B (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)) p :=
    ((FinalSlowBase.error_smooth H v upper B).contDiffAt
      (BaseResidual.past_isOpen.mem_nhds
        ⟨BaseChartJets.bandPoint_time (h := F.data.h) (ChartScales.Q_pos n) ht, mem_univ _⟩)).comp p
      (bandPoint_smooth _ _).contDiffAt
  have hA := PhaseJetBounds.norm_jet_comp_affine BaseResidual.past_isOpen
    (FinalSlowBase.error_smooth H v upper B) (bandLinear F.data.h (ChartScales.Q n)) (1, 0)
    (x := p) (by simpa [← bandPoint_affine] using
      (show BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p ∈ BaseResidual.past from
        ⟨BaseChartJets.bandPoint_time (h := F.data.h) (ChartScales.Q_pos n) ht, mem_univ _⟩)) j
  simp [← bandPoint_affine] at hA
  have hD : 0 ≤ CoordinateAlgebra.D F.data.h := by
    unfold CoordinateAlgebra.D; linarith [F.data.h_lt_half]
  change ‖iteratedFDeriv ℝ j (fun p => ChartScales.Q n ^ a •
    FinalSlowBase.error H v upper B (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply'
    (he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))]
  have hB := norm_smul (ChartScales.Q n ^ a : ℝ)
    (iteratedFDeriv ℝ j (fun p => FinalSlowBase.error H v upper B
      (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)) p)
  rw [hB,
    norm_of_nonneg (rpow_pos_of_pos (ChartScales.Q_pos n) a).le]
  calc
    _ ≤ ChartScales.Q n ^ a *
        (‖iteratedFDeriv ℝ j (FinalSlowBase.error H v upper B)
          (BaseChartJets.bandPoint F.data.h (ChartScales.Q n) p)‖ *
            ‖bandLinear F.data.h (ChartScales.Q n)‖ ^ j) :=
      mul_le_mul_of_nonneg_left hA (rpow_pos_of_pos (ChartScales.Q_pos n) a).le
    _ ≤ ChartScales.Q n ^ a * (C * ChartScales.Q n ^ r * 4 ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hb n p hp j hj) ((pow_le_pow_left₀ (norm_nonneg _)
          (bandLinear_bound (ChartScales.Q_pos n) (ChartScales.Q_le_one n) hD) j).trans
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hj) : ‖bandLinear F.data.h (ChartScales.Q n)‖ ^ j ≤ 4 ^ m) (by positivity)
        (mul_nonneg hC (rpow_pos_of_pos (ChartScales.Q_pos n) r).le))
        (rpow_pos_of_pos (ChartScales.Q_pos n) a).le
    _ = (C * 4 ^ m) * ChartScales.Q n ^ (a + r) := by
      rw [rpow_add (ChartScales.Q_pos n) a r]; ring
    _ ≤ (C * 4 ^ m) * ChartScales.epsilon F.data.h n ^ alpha := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (by positivity))
      rw [ChartScales.epsilon, ← rpow_mul (ChartScales.Q_pos n).le]
      exact rpow_le_rpow_of_exponent_ge (ChartScales.Q_pos n) (ChartScales.Q_le_one n) hE

theorem baseError_zero_angle n (x : BaseContextAssembly.Point) i :
    ActualBaseResidual.baseError H v upper B n (x, 0) i =
      normalizedBase H v upper B n (BaseContextAssembly.slowCoordinates x) i := by
  simp [ActualBaseResidual.baseError, ActualBaseResidual.errorAtScale, neg_zero,
    ActualBaseResidual.physicalPoint_zero_angle, CylindricalResidual.frame_apply,
    cos_zero, sin_zero, one_mul, zero_mul, sub_zero, zero_add, normalizedBase,
    BaseContextAssembly.physicalPoint, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp

end NormalizedBase

section NativeGaussianBounds

open CorrectionInitialization PrimaryCopyBounds PhaseJetBounds LocalizedWaveBounds
open ActualPrimaryBounds

variable {B N0 : ℕ}

/-- The genuine fast derivative of the Gaussian cutoff, multiplied by
the actual attached primary solution. -/
noncomputable def nativeGaussian (l : SignedLabel B N0) (x : Native) :
    HarmonicCalculus.ComplexVector :=
  fderiv ℝ (ActualPrimary.gaussian l.2) x (0, (0, 1)) •
    CurlClassBounds.complexify (ActualPrimary.attachedRawVelocity l.1 l.2 x)

theorem nativeGaussian_jets :
    NativeJets (signDomain (NativeBandExtension.radialDomain ActualPrimary.certificate
      ActualPrimary.modulation (ActualPrimary.choice B N0).prepared)) (nativeWeight (1 / 2))
      (nativeGaussian (B := B) (N0 := N0)) :=
  complex_velocity_native_jets.polynomial_smul (gaussian_polynomial.directional (0, (0, 1)))

theorem nativeGaussian_core (l : SignedLabel B N0) x
    (hx : nativeGaussian l x ≠ 0) : x.2 ∈ (ActualPrimary.clockWindow l.2).core := by
  apply ActualPrimary.attachedRawVelocity_core l.1 l.2 x
  intro hz
  exact hx (by simp [nativeGaussian, hz, map_zero, smul_zero])

noncomputable def nativeBandScales : GaussianTailFlat.BandScaleControl nativeStrip where
  power := ActualPrimary.h
  epsilon_eq := fun _ => rfl
  constant := 1
  constant_one_le := le_rfl
  degree := 1
  slow_le := fun n => by
    change max 1 (ChartScales.S n) ≤ 1 * (1 + ChartScales.S n) ^ 1
    simp only [pow_one, one_mul]
    have hS : 0 ≤ ChartScales.S n := by unfold ChartScales.S; positivity
    exact max_le (by linarith) (by linarith)

noncomputable def gaussianLengthLower : ℝ := 2 * ActualPrimary.slots.radius / 25

theorem gaussianLengthLower_pos : 0 < gaussianLengthLower := by
  unfold gaussianLengthLower
  exact div_pos (mul_pos (by norm_num) ActualPrimary.slots.radius_pos) (by norm_num)

theorem gaussianLength_near l n (hn : near l n) :
    gaussianLengthLower * ChartScales.S n ≤ (ActualPrimary.phases B N0 0).L l.2 := by
  have hs := ActualSignedGeometry.S_window_le
    (show 1 ≤ BaseChartJets.cellBand l.2 by have := label_large l; exact Nat.le_trans (by norm_num) this)
    (near_distance hn).1
  have hl := (ChartScales.slotLength_bounds ActualPrimary.slots.radius ActualPrimary.h
    ActualPrimary.slots.radius_pos.le ActualPrimary.outgoing.data.h_pos.le (label_large l)).1
  change 2 * ActualPrimary.slots.radius * ChartScales.S (BaseChartJets.cellBand l.2) ≤
    ChartScales.slotLength ActualPrimary.slots.radius ActualPrimary.h (BaseChartJets.cellBand l.2) at hl
  change _ ≤ ChartScales.slotLength ActualPrimary.slots.radius ActualPrimary.h (BaseChartJets.cellBand l.2)
  unfold gaussianLengthLower
  linarith [mul_le_mul_of_nonneg_left hs ActualPrimary.slots.radius_pos.le]

/-- Outside the active finite band window the copied field is identically
zero. The auxiliary length merely makes the global index bookkeeping total. -/
noncomputable def gaussianLength (l : SignedLabel B N0) (n : ℕ) : ℝ :=
  max ((ActualPrimary.phases B N0 0).L l.2) (gaussianLengthLower * ChartScales.S n)

theorem gaussianLength_pos (l : SignedLabel B N0) n : 0 < gaussianLength l n :=
  ((ActualPrimary.phases B N0 0).L_pos l.2).trans_le (le_max_left _ _)

theorem gaussianLength_eq l n (hn : near l n) :
    gaussianLength l n = (ActualPrimary.phases B N0 0).L l.2 :=
  max_eq_left (gaussianLength_near l n hn)

noncomputable def gaussianRate (B N0 : ℕ) : ℝ :=
  ActualGaussianCoverage.gaussianRate (ActualPrimary.choice B N0).prepared.M⁻¹
    (ActualPrimary.choice B N0).prepared.u

theorem gaussianRate_pos B N0 : 0 < gaussianRate B N0 :=
  ActualGaussianCoverage.prepared_gaussian_rate_pos ActualPrimary.certificate
    ActualPrimary.modulation (ActualPrimary.choice B N0).prepared

theorem nativeEnvelope_gaussian l {v}
    (hv : v ∈ Icc 0 ((ActualPrimary.phases B N0 0).L l.2)) :
    pulseEnvelope l v ≤ exp (-gaussianRate B N0 *
      (v / ((ActualPrimary.phases B N0 0).L l.2) - 1 / 2) ^ 2 *
        ((ActualPrimary.phases B N0 0).L l.2)) := by
  have hl := ActualGaussianCoverage.prepared_lambda_lower ActualPrimary.certificate
    ActualPrimary.modulation (ActualPrimary.choice B N0).prepared
    ActualPrimary.slots.radius_pos l.1 l.2
  have hA := ActualGaussianCoverage.gaussianRate_mono
    (ActualPrimary.choice B N0).prepared.u_pos hl
  have hb := ActualGaussianCoverage.referenceP_scaled_bound
    ((ActualPrimary.phases B N0 l.1).lam_pos l.2)
    ((ActualPrimary.phases B N0 l.1).u_pos l.2)
    ((ActualPrimary.phases B N0 l.1).L_pos l.2) (by norm_num : (0 : ℝ) < 1)
    (show v ∈ Icc 0 (((ActualPrimary.phases B N0 l.1).L l.2) / 1) by
      simpa [div_one, ActualPrimary.length_sign l.1 l.2] using hv)
  simp [one_mul, div_one, mul_one, ActualPrimary.length_sign l.1 l.2] at hb
  exact hb.trans (exp_le_exp.2 (by
    have hL := ((ActualPrimary.phases B N0 0).L_pos l.2).le
    change ActualGaussianCoverage.gaussianRate (ActualPrimary.choice B N0).prepared.M⁻¹
      (ActualPrimary.choice B N0).prepared.u ≤
      ActualGaussianCoverage.gaussianRate ((ActualPrimary.phases B N0 l.1).lam l.2)
        ((ActualPrimary.phases B N0 l.1).u l.2) at hA
    unfold gaussianRate
    nlinarith [mul_le_mul_of_nonneg_right hA
      (mul_nonneg (sq_nonneg (v / ((ActualPrimary.phases B N0 0).L l.2) - 1 / 2)) hL)]))

theorem periodizedGaussian_all_gains a β :
    LabelSumBounds.UniformClass nativeStrip (fun _ _ x => sqrt (nativeStrip.zeta x)) β
      (periodized a (nativeGaussian (B := B) (N0 := N0))) := by
  apply PeriodizedWaveBounds.copySum_uniformClass copyCells
    (fun _ _ _ _ => sqrt_nonneg _)
  · intro l n k x hx
    by_cases hn : near l n
    · have hf : nativeGaussian l (copyPoint l n k x) ≠ 0 := by
        intro hz
        exact hx (by simp [copied, ite_eq_left hn, hz, smul_zero])
      exact nativeGaussian_core l _ hf
    · exact (hx (by simp [copied, ite_eq_right hn])).elim
  · exact (fun (a β : ℝ) ↦ show PeriodizedWaveBounds.UniformLocalJets nativeStrip
        (fun _ _ x => sqrt (nativeStrip.zeta x)) β
        (fun l => (copyCells l).carrier)
        (copied a nativeGaussian) by
      let K : ℕ → SignedLabel B N0 × TorusInverse.Frequency → Set Native :=
        fun n i => {x | near i.1 n ∧ x ∈ (copyCells i.1).carrier n i.2}
      have hj := copied_uniformLocalJets (a := a) (nativeGaussian_jets (B := B) (N0 := N0))
      exact (show LocalClass nativeStrip
          (fun n (i : SignedLabel B N0 × TorusInverse.Frequency) => (copyCells i.1).carrier n i.2)
          (fun _ _ x => sqrt (nativeStrip.zeta x)) β
          (fun n i => copied a nativeGaussian i.1 n i.2) by
          apply (ActualGaussianCoverage.indexed_gaussian_weighted_all_gains (show LocalWave nativeStrip K (fun n i x => envelope i.1 n x) (1 / 2)
          (fun n i => copied a nativeGaussian i.1 n i.2) by
              refine ⟨fun n i x _ => mul_nonneg (sqrt_nonneg _) (envelope_nonneg i.1 n x),
                fun n i x hx hi => hj.smooth i.1 n i.2 x hx hi.2, ?_⟩
              intro m
              obtain ⟨C, hC, p, hb⟩ := hj.bounds m
              exact ⟨C, hC, p, fun n i x hx hi j hj => hb i.1 n i.2 x hx hi.2 j hj⟩) nativeBandScales
              (fun n i x => (copyPoint i.1 n i.2 x).2.2 / ((ActualPrimary.phases B N0 0).L i.1.2))
              (fun n i => gaussianLength i.1 n) (fun n i => gaussianLength_pos i.1 n)
              gaussianLengthLower gaussianLengthLower_pos (fun _ _ => le_max_right _ _)
              (gaussianRate_pos B N0)
              (fun n i x _ hi => by
                rw [gaussianLength_eq i.1 n hi.1, envelope_copy i.1 n i.2 hi.2]
                exact nativeEnvelope_gaussian i.1 hi.2.2)
              (fun n i x _ _ hm => by
                have hz := ((fun (l : SignedLabel B N0) {x : Native}
                (hx : |x.2.2 / ((ActualPrimary.phases B N0 0).L l.2) - 1 / 2| < 1 / 5) ↦ show nativeGaussian l =ᶠ[𝓝 x] fun _ => 0 by
                    have hc : ContinuousAt (fun z => z.2.2 / ((ActualPrimary.phases B N0 0).L l.2)) x :=
                      continuousAt_snd.snd.div_const _
                    have he : ActualPrimary.gaussian l.2 =ᶠ[𝓝 x] fun _ => 1 := (GaussianTailFlat.profile_eventually_one hx).comp_tendsto hc.tendsto
                    have hd : fderiv ℝ (ActualPrimary.gaussian l.2) =ᶠ[𝓝 x]
                        fderiv ℝ (fun _ => (1 : ℝ)) := he.fderiv
                    filter_upwards [hd] with z hz
                    simp [nativeGaussian, hz, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, zero_smul]) i.1 hm).comp_tendsto
                  (copyPoint_smooth i.1 n i.2).continuous.continuousAt.tendsto
                filter_upwards [hz] with y hy
                change nativeGaussian i.1 (copyPoint i.1 n i.2 y) = 0 at hy
                simp [copied, hy, smul_zero, ite_self]) β).enlarge
          intro n i x _ hi
          by_cases hn : near i.1 n
          · exact Or.inl ⟨hn, hi⟩
          · exact Or.inr (Eventually.of_forall (fun _ => ite_eq_right hn))).to_uniformLocalJets) a β

end NativeGaussianBounds

section InitialLabelSupport

open CorrectionInitialization ActualPrimaryBounds

variable {B N0 : ℕ}

/-- The original label's actual slow mask and Gaussian source rectangle,
on the common torus lift. The harmonic index does not change this set. -/
noncomputable def labelCarrier (l : SignedLabel B N0) (n : ℕ) : Set Point :=
  {x | ∃ k,
    (ActualPrimary.nativeSlow l.2 (ActualPrimary.toAbsolute n x),
      (ActualPrimary.geometry l.1 l.2).coordinates k (ActualPrimary.toAbsolute n x).2) ∈
      ActualGaussianCoverage.actualSourceCore ActualPrimary.certificate ActualPrimary.modulation
        (ActualPrimary.choice B N0).prepared l.2}

theorem labelCarrier_closed (l : SignedLabel B N0) n : IsClosed (labelCarrier l n) := by
  let q : Point → Native := fun x =>
    (ActualPrimary.nativeSlow l.2 (ActualPrimary.toAbsolute n x), (ActualPrimary.toAbsolute n x).2)
  rw [(show labelCarrier l n = q ⁻¹' ActualGaussianCoverage.sourceRegion
      (ActualGaussianCoverage.actualSlowCore ActualPrimary.certificate ActualPrimary.modulation
        (ActualPrimary.choice B N0).prepared l.2)
      (ActualPrimary.geometry l.1 l.2) ActualPrimary.slots.radius
      (ChartScales.slotLength ActualPrimary.slots.radius ActualPrimary.h (BaseChartJets.cellBand l.2)) 1 by
      ext x
      simp only [labelCarrier, mem_ofPred_eq, mem_preimage, ActualGaussianCoverage.sourceRegion,
        mem_inter_iff, ActualGaussianCoverage.actualSourceCore, mem_prod,
        HarmonicSourceSupport.nativeUnion, mem_iUnion, PeriodizedWaveBounds.nativeCell, q]
      exact exists_and_left)]
  exact (ActualGaussianCoverage.sourceRegion_closed
    (ActualGaussianCoverage.actualSlowCore_closed ActualPrimary.certificate ActualPrimary.modulation
      (ActualPrimary.choice B N0).prepared l.2) _ _ _ _).preimage ((((ActualPrimary.nativeSlow_smooth l.2).comp (ActualPrimary.toAbsolute_smooth n)).continuous).prodMk (ActualPrimary.toAbsolute_smooth n).continuous.snd : Continuous q)

end InitialLabelSupport

section ActualGaussianIdentification

open CorrectionInitialization ActualPrimaryBounds

variable {B N0 : ℕ}

noncomputable def chartGaussian (l : SignedLabel B N0) :
    ℕ → ActualPrimary.FullPoint → HarmonicCalculus.ComplexVector :=
  LinearWaveBounds.excludedSlotError (PrimaryResidualClass.directions (ActualPrimary.commonContext B))
    (ActualPrimary.chartCutoff l.1 l.2) (ActualPrimary.chartCoefficients l.1 l.2).amplitude 0

theorem chartCutoff_germ (l : SignedLabel B N0) n k
    {x}
    (hc : (ActualPrimaryDynamics.copyPoint l.1 l.2 n k x).2 ∈ (ActualPrimary.clockWindow l.2).core) :
    ActualPrimary.chartCutoff l.1 l.2 n =ᶠ[𝓝 x]
      fun y => ActualPrimary.gaussian l.2 (ActualPrimaryDynamics.copyPoint l.1 l.2 n k y) := by
  have he := PeriodicPhaseAssembly.periodicClock_germ (ActualPrimary.geometry l.1 l.2)
    (ActualPrimary.clockWindow l.2) (ActualPrimary.clockWindow_injective l.1 l.2) k
    (z := ActualPrimaryDynamics.coefficientPoint l.2 n x) hc
  filter_upwards [(ActualPrimaryDynamics.coefficientPoint_smooth l.2 n).continuous.continuousAt.eventually he]
    with y hy
  dsimp [ActualPrimaryDynamics.coefficientPoint] at hy
  change GaussianTailFlat.profile (_ / _) = GaussianTailFlat.profile (_ / _)
  rw [hy]
  rfl

theorem chartGaussian_germ (l : SignedLabel B N0) n k
    {x}
    (hc : (ActualPrimaryDynamics.copyPoint l.1 l.2 n k x).2 ∈ (ActualPrimary.clockWindow l.2).core) :
    chartGaussian l n =ᶠ[𝓝 x] fun y =>
      coefficientScale (2 * CoordinateAlgebra.A ActualPrimary.h + 1 / 2) l n •
        nativeGaussian l (ActualPrimaryDynamics.copyPoint l.1 l.2 n k y) := by
  filter_upwards [((chartCutoff_germ l n k hc).fderiv : fderiv ℝ (ActualPrimary.chartCutoff l.1 l.2 n) =ᶠ[𝓝 x] fderiv ℝ (fun y => ActualPrimary.gaussian l.2 (ActualPrimaryDynamics.copyPoint l.1 l.2 n k y))), ActualPrimaryDynamics.amplitude_germ l.1 l.2 n k hc] with y hy ha
  simp only [chartGaussian, LinearWaveBounds.excludedSlotError, LinearWaveBounds.GraphDirections.Dfast,
    HarmonicCalculus.along, Pi.zero_apply, smul_zero,
    add_zero, hy, ha]
  change fderiv ℝ (fun y => ActualPrimary.gaussian l.2 (ActualPrimaryDynamics.copyPoint l.1 l.2 n k y)) y
    ((PrimaryResidualClass.directions (ActualPrimary.commonContext B)).fastField n y) •
      (ActualPrimaryDynamics.velocityScale l.2 n • _) = _
  rw [(fun (l : SignedLabel B N0) n k
      x ↦ show fderiv ℝ (fun y => ActualPrimary.gaussian l.2 (ActualPrimaryDynamics.copyPoint l.1 l.2 n k y)) x
        ((PrimaryResidualClass.directions (ActualPrimary.commonContext B)).fastField n x) =
          ActualPrimaryDynamics.clockScale l.2 n *
            fderiv ℝ (ActualPrimary.gaussian l.2) (ActualPrimaryDynamics.copyPoint l.1 l.2 n k x) (0, (0, 1)) by
      change fderiv ℝ (ActualPrimary.gaussian l.2 ∘ ActualPrimaryDynamics.copyPoint l.1 l.2 n k) x _ = _
      have nativeGaussian_smooth (L : ActualPrimary.Label B N0) :
          ContDiff ℝ ∞ (ActualPrimary.gaussian L) := GaussianTailFlat.profile_contDiff.comp (contDiff_snd.snd.div_const _)
      rw [fderiv_comp x ((nativeGaussian_smooth l.2).differentiable (by simp)).differentiableAt
        (ActualPrimaryDynamics.copyPoint_hasFDerivAt l.1 l.2 n k x).differentiableAt,
        ContinuousLinearMap.comp_apply, (ActualPrimaryDynamics.copyPoint_hasFDerivAt l.1 l.2 n k x).fderiv,
        ActualPrimaryDynamics.copyLinear_fast]
      have he : (0, (0, ActualPrimaryDynamics.clockScale l.2 n)) =
          ActualPrimaryDynamics.clockScale l.2 n • ((0, (0, 1)) : Native) := by ext <;> simp
      rw [he, map_smul, smul_eq_mul])]
  simp only [nativeGaussian, smul_smul]
  rw [mul_right_comm, (fun l n ↦ show ActualPrimaryDynamics.clockScale l.2 n * ActualPrimaryDynamics.velocityScale l.2 n =
        coefficientScale (2 * CoordinateAlgebra.A ActualPrimary.h + 1 / 2) l n by
      unfold ActualPrimaryDynamics.clockScale ActualPrimaryDynamics.velocityScale
        coefficientScale PhysicalParticularWave.ratioPower
      rw [div_mul_div_comm, ← rpow_add (ChartScales.Q_pos n),
        ← rpow_add (ChartScales.Q_pos (BaseChartJets.cellBand l.2))]
      have he : 1 + ActualPrimary.h + CoordinateAlgebra.A ActualPrimary.h =
          2 * CoordinateAlgebra.A ActualPrimary.h + 1 / 2 := by unfold CoordinateAlgebra.A; ring
      rw [he])]

theorem chartGaussian_zero_no_copy (l : SignedLabel B N0) n {x}
    (hc : ∀ k,
      (ActualPrimaryDynamics.copyPoint l.1 l.2 n k x).2 ∉ (ActualPrimary.clockWindow l.2).core) :
    chartGaussian l n =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(ActualPrimaryDynamics.coefficient_zero_germs l.1 l.2 n hc).1] with y hy
  simp [chartGaussian, LinearWaveBounds.excludedSlotError, hy, Pi.zero_apply, smul_zero, add_zero]

theorem chartGaussian_zero_germ (l : SignedLabel B N0) n {x : ActualPrimary.FullPoint}
    (hx : x.1 ∉ labelCarrier l n) : chartGaussian l n =ᶠ[𝓝 x] fun _ => 0 := by
  exact notMem_tsupport_iff_eventuallyEq.1 (fun hz => hx
    (closure_minimal ((show support (chartGaussian l n) ⊆ Prod.fst ⁻¹' labelCarrier l n by
        intro x hx
        by_contra hn
        by_cases hc : ∃ k,
            (ActualPrimaryDynamics.copyPoint l.1 l.2 n k x).2 ∈ (ActualPrimary.clockWindow l.2).core
        · obtain ⟨k, hk⟩ := hc
          have hg := (chartGaussian_germ l n k hk).eq_of_nhds
          have hz : nativeGaussian l (ActualPrimaryDynamics.copyPoint l.1 l.2 n k x) = 0 := by
            by_contra hz
            exact hn ⟨k, (show support (nativeGaussian l) ⊆
         ActualGaussianCoverage.actualSourceCore ActualPrimary.certificate ActualPrimary.modulation
         (ActualPrimary.choice B N0).prepared l.2 by
                intro x hx
                have ha : ActualPrimary.attachedRawVelocity l.1 l.2 x ≠ 0 := by
                  intro hz
                  exact hx (by simp [nativeGaussian, hz, map_zero, smul_zero])
                have hr : ActualPrimary.rawVelocity l.1 l.2 x ≠ 0 := by
                  intro hz
                  exact (show ActualPrimary.outerRawVelocity l.1 l.2 x ≠ 0 by
                      intro hz
                      exact ha (by simp [ActualPrimary.attachedRawVelocity, WaveEdgeExtension.nativeExtension,
                        WaveEdgeExtension.extension, hz])) (by simp [ActualPrimary.outerRawVelocity, hz, smul_zero])
                have hm : ActualPrimary.spatialMask l.2 x.1 ≠ 0 := by
                  intro hz
                  exact hr (by simp [ActualPrimary.rawVelocity, PartitionedCovariance.amplitude, hz])
                have hs := ActualPrimary.spatialMask_native_support l.2 x.1 hm
                have ht := ActualPrimary.rawVelocity_transverse l.1 l.2 x hr
                have hg : |x.2.2 / ((ActualPrimary.phases B N0 0).L l.2) - 1 / 2| ≤ 1 / 3 := by
                  by_contra hn
                  have he : ActualPrimary.gaussian l.2 =ᶠ[𝓝 x] fun _ => 0 :=
                    (GaussianTailFlat.profile_eventually_zero (lt_of_not_ge hn)).comp_tendsto
                      (continuous_snd.snd.div_const _).continuousAt.tendsto
                  exact hx (by simp [nativeGaussian, he.fderiv_eq, fderiv_fun_const,
                    Pi.zero_apply, _root_.zero_apply, zero_smul])
                have hL := (ActualPrimary.phases B N0 0).L_pos l.2
                have hlo : (1 / 6 : ℝ) ≤ x.2.2 / ((ActualPrimary.phases B N0 0).L l.2) := by
                  linarith [(abs_le.1 hg).1]
                have hhi : x.2.2 / ((ActualPrimary.phases B N0 0).L l.2) ≤ 5 / 6 := by
                  linarith [(abs_le.1 hg).2]
                refine ⟨hs, ⟨ht.1.le, ht.2.le⟩, ?_, ?_⟩
                · change ((ActualPrimary.phases B N0 0).L l.2 / 1) / 6 ≤ x.2.2
                  simpa [div_eq_mul_inv, inv_one, mul_one, one_mul, mul_comm] using
                    (le_div_iff₀ hL).1 hlo
                · change x.2.2 ≤ 5 * ((ActualPrimary.phases B N0 0).L l.2 / 1) / 6
                  simpa [div_eq_mul_inv, inv_one, mul_one, one_mul, mul_comm, mul_assoc, mul_left_comm] using
                    (div_le_iff₀ hL).1 hhi) hz⟩
          exact hx (by rw [hg, hz, smul_zero])
        · exact hx (chartGaussian_zero_no_copy l n (not_exists.1 hc)).eq_of_nhds)) ((labelCarrier_closed l n).preimage continuous_fst) hz))

theorem dynamics_copyPoint_eq (l : SignedLabel B N0) n (hn : near l n)
    k (x : Native) θ :
    ActualPrimaryDynamics.copyPoint l.1 l.2 n k (ActualSignedGeometry.meanEquiv x, θ) =
      copyPoint l n k x := by
  have he := ActualPrimary.chart_nativePoint l.1 l.2 n (CommonWindow.index_le hn.2) k
    (ActualSignedGeometry.meanEquiv x)
  simp [ActualSignedGeometry.meanEquiv.symm_apply_apply] at he
  exact he

/-- The actual initialized Gaussian coefficient, uniformly in every
label and on the entire free auxiliary and angular lift. -/
theorem chartGaussian_all_gains β :
    LabelSumBounds.UniformClass (HarmonicWaveInteraction.productStrip strip)
      (fun _ _ x => sqrt (strip.zeta x.1)) β (chartGaussian (B := B) (N0 := N0)) := by
  have hh := UniformBlockBounds.uniform_reindex ActualSignedGeometry.meanEquiv.symm
    (periodizedGaussian_all_gains (B := B) (N0 := N0)
      (2 * CoordinateAlgebra.A ActualPrimary.h + 1 / 2) β)
  change LabelSumBounds.UniformClass strip (fun _ _ x => sqrt (strip.zeta x)) β
    (fun l n x => periodized (2 * CoordinateAlgebra.A ActualPrimary.h + 1 / 2)
      nativeGaussian l n (ActualSignedGeometry.meanEquiv.symm x)) at hh
  apply (uniform_lift hh).congr
  intro l n x hx
  simpa only [ActualSignedGeometry.meanEquiv.apply_symm_apply] using
    (fun l n {x : Native}
      (hx : x ∈ nativeStrip.domain) θ ↦ show periodized (2 * CoordinateAlgebra.A ActualPrimary.h + 1 / 2) nativeGaussian l n x =
        chartGaussian l n (ActualSignedGeometry.meanEquiv x, θ) by
        let a := 2 * CoordinateAlgebra.A ActualPrimary.h + 1 / 2
        have hs (k : TorusInverse.Frequency) : support (copied a nativeGaussian l n k) ⊆
            (copyCells l).carrier n k := by
          intro y hy
          by_cases hn : near l n
          · have hg : nativeGaussian l (copyPoint l n k y) ≠ 0 := by
              intro hz
              exact hy (by simp only [copied, ite_eq_left hn, hz, smul_zero])
            exact nativeGaussian_core l _ hg
          · exact (hy (by simp only [copied, ite_eq_right hn])).elim
        by_cases hn : near l n
        · by_cases hc : ∃ k, x ∈ (copyCells l).carrier n k
          · obtain ⟨k, hk⟩ := hc
            have hB := dynamics_copyPoint_eq l n hn k x θ
            have hA : (ActualPrimaryDynamics.copyPoint l.1 l.2 n k
                (ActualSignedGeometry.meanEquiv x, θ)).2 ∈ (ActualPrimary.clockWindow l.2).core := by
              rw [hB]
              exact hk
            rw [(chartGaussian_germ l n k hA).eq_of_nhds, hB]
            exact (PeriodizedWaveBounds.copySum_germ (copyCells l) n
              (copied a nativeGaussian l n) hs hk).eq_of_nhds.trans (ite_eq_left hn)
          · have hA : ∀ k, (ActualPrimaryDynamics.copyPoint l.1 l.2 n k
                (ActualSignedGeometry.meanEquiv x, θ)).2 ∉ (ActualPrimary.clockWindow l.2).core := by
              intro k hk
              rw [dynamics_copyPoint_eq l n hn k x θ] at hk
              exact hc ⟨k, hk⟩
            rw [(chartGaussian_zero_no_copy l n hA).eq_of_nhds]
            exact (PeriodizedWaveBounds.copySum_zero_germ (copyCells l) n
              (copied a nativeGaussian l n) hs (not_exists.1 hc)).eq_of_nhds
        · have hC : (ActualPrimary.chartCoefficients l.1 l.2).amplitude n
              (ActualSignedGeometry.meanEquiv x, θ) = 0 := by
            rw [← periodized_velocity_eq l n hx θ]
            simp only [periodized, PeriodizedWaveBounds.copySum, copied, ite_eq_right hn, tsum_zero]
          simp only [periodized, PeriodizedWaveBounds.copySum, copied, ite_eq_right hn, tsum_zero,
            chartGaussian, LinearWaveBounds.excludedSlotError, hC, Pi.zero_apply, smul_zero, add_zero]) l n (x := ActualSignedGeometry.meanEquiv.symm x.1) hx x.2

theorem gaussianCoefficient_all_gains β i j :
    LabelSumBounds.UniformClass strip (fun _ _ x => sqrt (strip.zeta x)) β
      (fun l : SignedLabel B N0 => fun n x => ErrorHarmonics.conjugatePair 1
        (fun y => chartGaussian l n (y, 0) i) j x) := UniformBlockBounds.pair_uniform ((UniformBlockBounds.uniform_slice (chartGaussian_all_gains (B := B) (N0 := N0) β) : LabelSumBounds.UniformClass strip (fun _ => fun _ x => sqrt (strip.zeta x)) β (fun l n x => chartGaussian l n (x, 0))).map (ContinuousLinearMap.proj i) : LabelSumBounds.UniformClass strip (fun _ => fun _ x => sqrt (strip.zeta x)) β (fun l n x => chartGaussian l n (x, 0) i)) 1 j

end ActualGaussianIdentification

section FlatProducts

variable {D : Type} {I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {s : StripData D} {w : I → ℕ → D → ℝ} {K : I → ℕ → Set D}
  {f g : I → ℕ → D → ℂ}

end FlatProducts

section FullGaussian

open CorrectionInitialization ActualPrimaryBounds

variable {B N0 : ℕ}

noncomputable abbrev gaussianStrip : StripData ActualPrimary.FullPoint :=
  HarmonicWaveInteraction.productStrip strip

theorem chartGaussian_cut_support (l : SignedLabel B N0) n {x}
    (hx : chartGaussian l n x ≠ 0) :
    x ∈ support (((ActualPrimary.chartCoefficients l.1 l.2).withCutoff
      (ActualPrimary.chartCutoff l.1 l.2)).amplitude n) := by
  have ha : (ActualPrimary.chartCoefficients l.1 l.2).amplitude n x ≠ 0 := by
    intro hz
    exact hx (by simp [chartGaussian, LinearWaveBounds.excludedSlotError,
      hz, Pi.zero_apply, smul_zero, add_zero])
  exact smul_ne_zero (show ActualPrimary.chartCutoff l.1 l.2 n x ≠ 0 by
      intro hz
      have hA : IsLocalMin (ActualPrimary.chartCutoff l.1 l.2 n) x := by
        apply Eventually.of_forall
        intro y
        rw [hz]
        exact (GaussianTailFlat.profile_mem_Icc _).1
      exact hx (by simp [chartGaussian, LinearWaveBounds.excludedSlotError,
        LinearWaveBounds.GraphDirections.Dfast, HarmonicCalculus.along, hA.fderiv_eq_zero,
        _root_.zero_apply, Pi.zero_apply, zero_smul, smul_zero, add_zero])) ha

end FullGaussian

section InitialAliases

open CorrectionInitialization ActualPrimaryBounds

variable {B N0 : ℕ}

theorem primary_axial_class (d : ActualInitialMean.PrimaryData B N0) :
    MeanClass strip (1 - ChartScales.kappa)
      ((ActualInitialMean.primary B N0).axialResidual (ActualPrimary.commonContext B)) := by
  unfold ActualInitialMean.PrimaryData at d
  exact (MovingInitialization.zeroMean_reconstructed_bounds
      (cL := FinalSlowBase.edgeExponent ActualPrimary.nominal / 4) (cR := 1) ActualPrimary.standardRegion
      ActualPrimary.commonGauge (PrimaryTargetBounds.leftRadius_pos ActualPrimary.nominal)
      d.exponent_pos (div_pos (FinalSlowBase.edgeExponent_pos ActualPrimary.nominal) (by norm_num)) zero_lt_one
      (ChartScales.epsilon ActualPrimary.h) BaseContextAssembly.slowScale
      (ChartScales.epsilon_pos ActualPrimary.h)
      (ChartScales.epsilon_le_one ActualPrimary.h ActualPrimary.outgoing.data.h_pos.le)
      BaseContextAssembly.one_le_slowScale d.gauge_length (ActualPrimary.commonContext B)
      (ActualInitialMean.seed B N0) d.operators d.localOperators d.mean_zero d.covariance
      d.covariance_smooth d.covariance_support d.theta d.axial).2.2.2.1

theorem temporalAlias_all_gains_of_primaryData (d : ActualInitialMean.PrimaryData B N0) β :
    MeanClass strip β (fun n x => VariableGaugeMean.temporalAliasState ActualPrimary.commonGauge
      ActualPrimary.h (CommonWindow.index ActualPrimary.h) (ActualPrimary.commonContext B)
      (ActualInitialMean.primary B N0) n (x,0)) ∧
    MeanClass gaussianStrip β (VariableGaugeMean.temporalAliasState ActualPrimary.commonGauge
      ActualPrimary.h (CommonWindow.index ActualPrimary.h) (ActualPrimary.commonContext B)
      (ActualInitialMean.primary B N0)) := by
  have hh := GaugeExcludedBounds.temporalAliasState_mean_bounds ActualPrimary.standardRegion
    (PrimaryTargetBounds.leftRadius_pos ActualPrimary.nominal)
    (PrimaryTargetBounds.radii_ordered ActualPrimary.nominal)
    (div_pos (FinalSlowBase.edgeExponent_pos ActualPrimary.nominal) (by norm_num)) zero_lt_one
    ActualPrimary.outgoing.data.h_pos (by norm_num : (1 : ℝ) ≠ 0)
    (CommonWindow.index ActualPrimary.h) (CommonWindow.gap ActualPrimary.h)
    (CommonWindow.native_le_index_add ActualPrimary.h ActualPrimary.outgoing.data.h_pos.le)
    (fun n => (CommonWindow.index_le_native ActualPrimary.h n).trans (Nat.le_add_right _ _))
    BaseContextAssembly.slowScale BaseContextAssembly.one_le_slowScale (fun _ => le_max_right _ _)
    (ActualPrimary.commonContext B) (ActualInitialMean.primary B N0)
    (ActualInitialCoherence.primary_primitive B N0)
    (by dsimp [GaugeExcludedBounds.actualGauge]
        rw [← ActualInitialCoherence.commonGauge_eq_similarity]; rfl) rfl rfl
    (primary_axial_class d) β
  dsimp [GaugeExcludedBounds.actualGauge] at hh
  rw [← ActualInitialCoherence.commonGauge_eq_similarity] at hh
  exact hh

theorem pressureAlias_all_gains_of_cumulative (d : ActualInitialMean.PrimaryData B N0)
    (hu : CorrectionState.CumulativeBounds strip (ActualInitialMean.ranked B N0)) β :
    MeanClass strip β (fun n x => VariableGaugeMean.pressureAliasState ActualPrimary.commonGauge
      (ActualPrimary.commonContext B) (ActualInitialMean.ranked B N0) n (x,0)) ∧
    MeanClass gaussianStrip β (VariableGaugeMean.pressureAliasState ActualPrimary.commonGauge
      (ActualPrimary.commonContext B) (ActualInitialMean.ranked B N0)) := by
  unfold ActualInitialMean.PrimaryData at d
  have hh := GaugeExcludedBounds.pressureAliasState_mean_bounds ActualPrimary.standardRegion
    (PrimaryTargetBounds.leftRadius_pos ActualPrimary.nominal)
    (PrimaryTargetBounds.radii_ordered ActualPrimary.nominal)
    (div_pos (FinalSlowBase.edgeExponent_pos ActualPrimary.nominal) (by norm_num)) zero_lt_one
    ActualPrimary.outgoing.data.h_pos (by norm_num : (1 : ℝ) ≠ 0)
    (CommonWindow.index ActualPrimary.h) (CommonWindow.gap ActualPrimary.h)
    (CommonWindow.native_le_index_add ActualPrimary.h ActualPrimary.outgoing.data.h_pos.le)
    BaseContextAssembly.slowScale BaseContextAssembly.one_le_slowScale (fun _ => le_max_right _ _)
    (ActualPrimary.commonContext B) (ActualInitialMean.ranked B N0)
    (ActualInitialCoherence.ranked_primitive B N0) d.operators d.base hu (show ∀ i j, MeanClass strip 1 ((ActualInitialMean.ranked B N0).covariance i j) by
        intro i j
        simp [CorrectionState.State.covariance, ActualInitialMean.ranked,
          ActualInitialMean.temporal, VariableGaugeMean.rankStageState,
          VariableGaugeMean.temporalStageState, VariableGaugeMean.reconstructState,
          CorrectionState.State.addIncrement, add_zero]
        exact d.covariance i j) β
  dsimp [GaugeExcludedBounds.actualGauge] at hh
  rw [← ActualInitialCoherence.commonGauge_eq_similarity] at hh
  exact hh

theorem initialAlias_all_gains_of_data (d : ActualInitialMean.PrimaryData B N0)
    (hu : CorrectionState.CumulativeBounds strip (ActualInitialMean.ranked B N0)) β :
    MeanClass strip β (ActualInitialMean.initialAlias B N0) := (temporalAlias_all_gains_of_primaryData d β).1.add
    (pressureAlias_all_gains_of_cumulative d hu β).1

/-- The two actual gauge aliases of the initialized state, with no
quantitative input assumptions on a residual or an alias. -/
theorem initialAlias_all_gains B N0 β :
    MeanClass strip β (ActualInitialMean.initialAlias B N0) :=
  initialAlias_all_gains_of_data (ActualInitialMean.primary_mean_data B N0)
    (ActualInitialMean.rank_bounds B N0).cumulative β

end InitialAliases

section TotalExcluded

open CorrectionInitialization ActualPrimaryBounds

end TotalExcluded

section ConstructedEndpoint

open CorrectionInitialization ActualPrimaryBounds

end ConstructedEndpoint

end NavierStokes.ActualInitialExcluded
