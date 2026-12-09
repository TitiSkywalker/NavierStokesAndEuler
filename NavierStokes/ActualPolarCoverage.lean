module

public import NavierStokes.PhysicalResidualJetBounds
public import NavierStokes.ActualInitialization
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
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
open Real

@[expose] public section

/-!
# Actual polar graph coverage of the nominal active annulus

The geometric hypotheses are the nominal closed active annulus and the strict
dyadic choice q ≤ Q n < 2 * q. Chart coverage is a conclusion. The native
open domain allows every positive radius and retains the actual slow region;
the smaller weighted strip is reached through its closure at radial endpoints.
-/

noncomputable section

namespace NavierStokes.ActualPolarCoverage

open Set Function Filter ProblemStatement CorrectionInitialization
open PhysicalWaveSum PhysicalGraphBounds PhysicalMeanJetBounds
open scoped Topology

abbrev Point := PhysicalMeanJetBounds.Point
abbrev Cylinder := PhysicalResidualJetBounds.Cylinder

noncomputable def active : Set SpaceTime :=
  {w | (SlowBorelBase.cartesianChart ActualPrimary.h w).2.1 ∈
    Icc (NominalConeAssembly.activeLeft ActualPrimary.nominal)
      (NominalConeAssembly.activeRight ActualPrimary.nominal)}

noncomputable def inner : ℝ :=
  PrimaryTargetBounds.leftRadius ActualPrimary.nominal / 4

noncomputable def outer : ℝ :=
  2 * PrimaryTargetBounds.rightRadius ActualPrimary.nominal

noncomputable def nativeDomain : Set Cylinder :=
  HarmonicResidual.liftDomain
    (ActualInitialization.geometry.domain ∩ {x : Point | 0 < x.1})

theorem inner_pos : 0 < inner :=
  div_pos (PrimaryTargetBounds.leftRadius_pos ActualPrimary.nominal) (by norm_num)

theorem nativeDomain_open : IsOpen nativeDomain :=
  HarmonicResidual.liftDomain_open
    (ActualInitialization.geometry.domain_open.inter
      (isOpen_lt continuous_const continuous_fst))

theorem nativeDomain_radius_pos {x} (hx : x ∈ nativeDomain) :
    0 < x.1.1 := hx.1.2

/-! ## Scale identities independent of the particular actual profile -/

theorem graph_radius_nonneg h n d w :
    0 ≤ (graph h n d w).1 := by simp [graph_radius, PolarCharts.radius_nonneg]

theorem graph_profileRadius_sq {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    n d {w} (hw : w ∈ preterminal) :
    ((graph h n d w).1 /
      VariableGaugeMean.qLength (2 * h) (graph h n d w).2.1) ^ 2 / 2 =
        (SlowBorelBase.cartesianChart h w).2.1 := by
  have hQ := ChartScales.Q_pos n
  change ((graph h n d w).1 /
    sqrt (SimilarityCoordinates.coordinateQ (2 * h) (graph h n d w).2.1)) ^ 2 / 2 = _
  rw [div_pow, sq_sqrt (show 0 < SimilarityCoordinates.coordinateQ (2 * h) (graph h n d w).2.1 by
      rw [graph_q_eq hh hh1 n d hw]
      exact div_pos (physicalQ_pos hh hh1 hw) hQ).le, (fun h (n d : ℕ) w ↦ show (graph h n d w).1 ^ 2 =
        (w.2 0 ^ 2 + w.2 1 ^ 2) / ChartScales.Q n by
      rw [graph_radius, PolarCharts.radius_sq]
      change (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * w.2 0) ^ 2 +
        (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * w.2 1) ^ 2 = _
      calc
        _ = (ChartScales.Q n ^ (-(1 / 2 : ℝ))) ^ 2 *
            (w.2 0 ^ 2 + w.2 1 ^ 2) := by ring
        _ = _ := by rw [(show (ChartScales.Q n ^ (-(1 / 2 : ℝ))) ^ 2 =
          (ChartScales.Q n)⁻¹ by
            rw [← rpow_mul_natCast (ChartScales.Q_pos n).le]
            norm_num [rpow_neg_one])]; ring), graph_q_eq hh hh1 n d hw]
  change ((w.2 0 ^ 2 + w.2 1 ^ 2) / ChartScales.Q n /
    (physicalQ h w / ChartScales.Q n)) / 2 =
      ((w.2 0 ^ 2 + w.2 1 ^ 2) / 2) / physicalQ h w
  rw [div_div_div_cancel_right₀ hQ.ne']
  ring

theorem graph_profileRadius_mem {F}
    (W : NominalProfile.Witness F) n d {w}
    (hw : w ∈ preterminal)
    (hactive : (SlowBorelBase.cartesianChart F.data.h w).2.1 ∈
      Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) :
    (graph F.data.h n d w).1 /
      VariableGaugeMean.qLength (2 * F.data.h) (graph F.data.h n d w).2.1 ∈
        Icc (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W) := by
  have hsq := graph_profileRadius_sq F.data.h_pos F.data.h_lt_half n d hw
  have hr := div_nonneg (graph_radius_nonneg F.data.h n d w)
    (graph_length_pos F.data.h_pos F.data.h_lt_half n d hw).le
  have hA : PrimaryTargetBounds.leftRadius W ^ 2 =
      2 * NominalConeAssembly.activeLeft W :=
    sq_sqrt (mul_nonneg (by norm_num) (NominalConeAssembly.activeLeft_pos W).le)
  have hB : PrimaryTargetBounds.rightRadius W ^ 2 =
      2 * NominalConeAssembly.activeRight W :=
    sq_sqrt (mul_nonneg (by norm_num) (LeadingStressWeights.activeRight_pos W).le)
  constructor
  · apply (sq_le_sq₀ (PrimaryTargetBounds.leftRadius_pos W).le hr).1
    linarith [hactive.1]
  · apply (sq_le_sq₀ hr (PrimaryTargetBounds.rightRadius_pos W).le).1
    linarith [hactive.2]

/-! ## Closure of a moving strip, including both radial endpoints -/

/-! ## The actual selected band belongs to the native slow window -/

theorem graph_slow_mem_standard {h} hh (hh1 : h < 1 / 2)
    n d {w} (hw : w ∈ preterminal)
    (hqQ : physicalQ h w ≤ ChartScales.Q n)
    (hQq : ChartScales.Q n < 2 * physicalQ h w) :
    (graph h n d w).2.1 ∈ (ActualSignedGeometry.standardSlowRegion hh hh1).carrier := by
  change 0 < (graph h n d w).2.1.1 ∧
    SimilarityCoordinates.coordinateQ (2 * h) (graph h n d w).2.1 ∈ Ioo (1 / 2 : ℝ) 2
  refine ⟨graph_time_pos h n d hw, ?_⟩
  rw [graph_q_eq hh hh1 n d hw]
  have hQ := ChartScales.Q_pos n
  constructor
  · apply (lt_div_iff₀ hQ).2
    linarith
  · apply (div_lt_iff₀ hQ).2
    linarith

theorem selected_mean_domain n d {w} (hw : w ∈ preterminal)
    (hqQ : physicalQ ActualPrimary.h w ≤ ChartScales.Q n)
    (hQq : ChartScales.Q n < 2 * physicalQ ActualPrimary.h w) :
    graph ActualPrimary.h n d w ∈ ActualInitialization.geometry.domain :=
  graph_slow_mem_standard ActualPrimary.outgoing.data.h_pos
    ActualPrimary.outgoing.data.h_lt_half n d hw hqQ hQq

theorem selected_mean_radius_pos n d {w} (hw : w ∈ preterminal)
    (hactive : w ∈ active) : 0 < (graph ActualPrimary.h n d w).1 := by
  have hA := graph_length_pos ActualPrimary.outgoing.data.h_pos
    ActualPrimary.outgoing.data.h_lt_half n d hw
  exact (mul_pos (PrimaryTargetBounds.leftRadius_pos ActualPrimary.nominal) hA).trans_le
    ((le_div_iff₀ hA).1 (graph_profileRadius_mem ActualPrimary.nominal n d hw hactive).1)

theorem selected_annulus n {w} (hw : w ∈ preterminal)
    (hactive : w ∈ active)
    (hqQ : physicalQ ActualPrimary.h w ≤ ChartScales.Q n)
    (hQq : ChartScales.Q n < 2 * physicalQ ActualPrimary.h w) :
    scaledRadial n w ∈ annulus inner outer := by
  have hq := physicalQ_pos ActualPrimary.outgoing.data.h_pos
    ActualPrimary.outgoing.data.h_lt_half hw
  have hB := graph_length_pos ActualPrimary.outgoing.data.h_pos
    ActualPrimary.outgoing.data.h_lt_half n 0 hw
  have hC := graph_length_bounds ActualPrimary.outgoing.data.h_pos
    ActualPrimary.outgoing.data.h_lt_half n 0 hw (show physicalQ ActualPrimary.h w / 2 ≤ ChartScales.Q n by linarith) hQq.le
  have hr := graph_profileRadius_mem ActualPrimary.nominal n 0 hw hactive
  have hF := (le_div_iff₀ hB).1 hr.1
  have hE := (div_le_iff₀ hB).1 hr.2
  have ha := PrimaryTargetBounds.leftRadius_pos ActualPrimary.nominal
  have hb := PrimaryTargetBounds.rightRadius_pos ActualPrimary.nominal
  have hA : PrimaryTargetBounds.leftRadius ActualPrimary.nominal / 2 ≤
      (graph ActualPrimary.h n 0 w).1 := by
        nlinarith [hC.1]
  have hD : (graph ActualPrimary.h n 0 w).1 ≤
      2 * PrimaryTargetBounds.rightRadius ActualPrimary.nominal := by
        nlinarith [hC.2]
  rw [graph_radius] at hA hD
  refine ⟨?_, ?_⟩
  · grind [outer, Metric.mem_closedBall, dist_zero_right, PolarCharts.norm_le_radius]
  · change PrimaryTargetBounds.leftRadius ActualPrimary.nominal / 4 ≤ ‖scaledRadial n w‖
    linarith only [hA, PolarCharts.radius_le_two_norm (scaledRadial n w)]

theorem selected_polar_nativeDomain j n d
    {w} (hw : w ∈ preterminal) (hactive : w ∈ active)
    (hqQ : physicalQ ActualPrimary.h w ≤ ChartScales.Q n)
    (hQq : ChartScales.Q n < 2 * physicalQ ActualPrimary.h w)
    (hj : scaledRadial n w ∈ PolarCharts.chartDomain inner j) :
    PhysicalResidualJetBounds.polarGraph inner ActualPrimary.h j n d w ∈ nativeDomain := by
  rw [PhysicalResidualJetBounds.polarGraph_eq_meanGraph inner_pos ActualPrimary.h j n d hj]
  exact ⟨⟨selected_mean_domain n d hw hqQ hQq, selected_mean_radius_pos n d hw hactive⟩,
    mem_univ _⟩

theorem selected_polar_closure j n d
    {w} (hw : w ∈ preterminal) (hactive : w ∈ active)
    (hqQ : physicalQ ActualPrimary.h w ≤ ChartScales.Q n)
    (hQq : ChartScales.Q n < 2 * physicalQ ActualPrimary.h w)
    (hj : scaledRadial n w ∈ PolarCharts.chartDomain inner j) :
    PhysicalResidualJetBounds.polarGraph inner ActualPrimary.h j n d w ∈
      closure (HarmonicResidual.liftDomain ActualInitialization.geometry.strip.domain) := by
  rw [PhysicalResidualJetBounds.polarGraph_eq_meanGraph inner_pos ActualPrimary.h j n d hj]
  apply (fun G {x : Point}
      (hx : x ∈ G.domain)
      hr
      theta ↦ show (x, theta) ∈ closure (HarmonicResidual.liftDomain G.strip.domain) by
      exact (continuous_id.prodMk continuous_const : Continuous (fun y => (y, theta))).continuousAt.continuousWithinAt.mem_closure (show x ∈ closure G.strip.domain by
          let ell := sqrt (MeanRankUpdate.chartQ G.coord x)
          have hA : 0 < ell := sqrt_pos.2 (G.region.chartQ_pos hx)
          let f : ℝ → Point := fun r => (r * ell, x.2)
          have hf : Continuous f := (continuous_id.mul continuous_const).prodMk continuous_const
          have hC : x.1 / ell ∈ closure (Ioo G.patch.a G.patch.b) := by
            rw [closure_Ioo G.patch.a_lt_b.ne]
            exact hr
          have hB := hf.continuousAt.continuousWithinAt.mem_closure hC (show MapsTo f (Ioo G.patch.a G.patch.b) G.strip.domain by
              intro r hr
              apply (LocalSignedRequest.movingStrip_domain G.region G.patch.a G.patch.b
                G.leftWeight G.rightWeight G.patch.a_pos G.left_pos G.right_pos G.epsilon G.slow
                G.epsilon_pos G.epsilon_le_one G.slow_ge_one (f r)).2
              refine ⟨hx, ?_⟩
              change r * ell / ell ∈ Ioo G.patch.a G.patch.b
              simpa [mul_div_cancel_right₀ _ hA.ne'] using hr)
          have hfx : f (x.1 / ell) = x := by
            dsimp [f]
            rw [div_mul_cancel₀ _ hA.ne']
          rwa [hfx] at hB)
        (fun y hy => ⟨hy, mem_univ theta⟩)) ActualInitialization.geometry
    (selected_mean_domain n d hw hqQ hQq)
  change (graph ActualPrimary.h n d w).1 /
    VariableGaugeMean.qLength (2 * ActualPrimary.h) (graph ActualPrimary.h n d w).2.1 ∈
      Icc (PrimaryTargetBounds.leftRadius ActualPrimary.nominal)
        (PrimaryTargetBounds.rightRadius ActualPrimary.nominal)
  exact graph_profileRadius_mem ActualPrimary.nominal n d hw hactive

/-! ## Selection above an arbitrary certified floor -/

end NavierStokes.ActualPolarCoverage
