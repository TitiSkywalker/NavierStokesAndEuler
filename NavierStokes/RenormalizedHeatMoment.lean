module

public import NavierStokes.SimilarityProfile
public import NavierStokes.HeatedOutgoing
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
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
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import NavierStokes.OutgoingDilation
public import NavierStokes.ParametricHeatTail
public import NavierStokes.ParametricRephase
open Real

@[expose] public section

/-!
# The renormalized angular moment and physical axial viscosity

The nonintegrable reference power is independent of physical axial position.
It is subtracted before integration. Local constancy of the exterior heat
carrier supplies compact support for every axial derivative of the difference.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.RenormalizedHeatMoment
open scoped Topology ContDiff

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

/-! ## Smooth integrals of locally uniformly supported differences -/

noncomputable def parameterJet (F : ℝ × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv n (fun z => F (z, p.2)) p.1

theorem parameterJet_continuous {F} (hF : ContDiff ℝ ∞ F) n :
    Continuous (parameterJet F n) := by
  have hj : ContDiff ℝ ∞ (ParametricRephase.parameterJet F n) := by
    simpa [univ_prod_univ, contDiffOn_univ] using
      ParametricRephase.parameterJet_contDiffOn F univ isOpen_univ hF.contDiffOn n
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) ℝ).symm.continuous.comp hj.continuous

theorem iteratedDeriv_zero_function n :
    iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by aesop

/-- Only the positive integration half-line needs a common support radius. -/
def LocallyUniformSupport (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ z, ∃ ε B, 0 < ε ∧ 0 < B ∧
    ∀ y ∈ Metric.ball z ε, ∀ r, B ≤ r → F (y, r) = 0

theorem supported_locally_dominated {F} (hF : ContDiff ℝ ∞ F)
    (hs : LocallyUniformSupport F) :
    SmoothParameterIntegral.LocallyDominatedDeriv (fun z r => F (z, r))
      (volume.restrict (Ioi 0)) := by
  intro n z
  obtain ⟨ε, B, hε, hB, hA⟩ := hs z
  have hc : IsCompact (Metric.closedBall z (ε / 2) ×ˢ Icc (0 : ℝ) B) :=
    (isCompact_closedBall z (ε / 2)).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (parameterJet_continuous hF n).continuousOn
  let bound : ℝ → ℝ := (Icc (0 : ℝ) B).indicator (fun _ => max C 0)
  have hb : Integrable bound (volume.restrict (Ioi 0)) := by
    have hc : IntegrableOn (fun _ => max C 0) (Icc (0 : ℝ) B) := continuous_const.integrableOn_Icc
    exact (hc.integrable_indicator measurableSet_Icc).restrict
  refine ⟨ε / 2, by linarith, bound, hb, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  intro y hy
  by_cases hrB : r ≤ B
  · have hp : r ∈ Icc (0 : ℝ) B := ⟨hr.le, hrB⟩
    rw [show bound r = max C 0 by exact indicator_of_mem hp _]
    exact (hC (y, r) ⟨Metric.ball_subset_closedBall hy, hp⟩).trans (le_max_left _ _)
  · have hy' : y ∈ Metric.ball z ε := Metric.ball_subset_ball (by linarith) hy
    change ‖parameterJet F n (y, r)‖ ≤ bound r
    rw [((fun {F : ℝ × ℝ → ℝ} {z ε B y r : ℝ}
        (hs : ∀ x ∈ Metric.ball z ε, ∀ r : ℝ, B ≤ r → F (x, r) = 0)
        (hy : y ∈ Metric.ball z ε) (hr : B ≤ r) n ↦ show parameterJet F n (y, r) = 0 by
          have he : (fun x => F (x, r)) =ᶠ[𝓝 y] (fun _ => 0) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hy] with x hx
            exact hs x hx r hr
          simpa [parameterJet, iteratedDeriv_zero_function] using he.iteratedDeriv_eq n) hA hy' (le_of_not_ge hrB) n), norm_zero]
    exact indicator_nonneg (fun _ _ => le_max_right C 0) r

theorem parameterJet_measurable {F} (hF : ContDiff ℝ ∞ F) n z :
    AEStronglyMeasurable (fun r => parameterJet F n (z, r)) (volume.restrict (Ioi 0)) :=
  ((parameterJet_continuous hF n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

noncomputable def centered (u : ℝ × ℝ → ℝ) (z0 : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 ^ 2 * (u p - u (z0, p.2))

noncomputable def renormalizedMoment (u : ℝ × ℝ → ℝ) (reference : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ 2 * (u (z, r) - reference r)

theorem centered_contDiff {u} (hu : ContDiff ℝ ∞ u) z0 :
    ContDiff ℝ ∞ (centered u z0) :=
  (contDiff_snd.pow 2).mul (hu.sub (hu.comp (contDiff_const.prodMk contDiff_snd)))

/-- A locally common exterior carrier is independent of the axial parameter. -/
def CommonExterior (u : ℝ × ℝ → ℝ) (tail : ℝ → ℝ) : Prop :=
  ∀ z, ∃ ε B, 0 < ε ∧ 0 < B ∧
    ∀ y ∈ Metric.ball z ε, ∀ r, B ≤ r → u (y, r) = tail r

theorem centered_support {u} {tail}
    (he : CommonExterior u tail) z0 : LocallyUniformSupport (centered u z0) := by
  obtain ⟨ε0, B0, hε0, hB0, he0⟩ := he z0
  intro z
  obtain ⟨ε, B, hε, hB, hz⟩ := he z
  refine ⟨ε, max B B0, hε, hB.trans_le (le_max_left _ _), ?_⟩
  intro y hy r hr
  simp [centered, hz y hy r ((le_max_left _ _).trans hr),
    he0 z0 (Metric.mem_ball_self hε0) r ((le_max_right _ _).trans hr), sub_self, mul_zero]

/-! ## The actual implicit physical coordinates -/

noncomputable def A (h : ℝ) : ℝ := 1 / 2 + h
noncomputable def Q (h τ z : ℝ) : ℝ := SimilarityCoordinates.coordinateQ (2 * h) (τ, z)
noncomputable def eta (h τ z : ℝ) : ℝ := SimilarityCoordinates.coordinateEta (2 * h) (τ, z)

noncomputable def referencePower (h C r : ℝ) : ℝ := C * (r ^ 2 / 2) ^ (-A h)

noncomputable def heatCarrier (h C τ r : ℝ) : ℝ :=
  C * RadialHeatProfile.radialProfile (1 + h) τ r

/-- `F` is the signed radial angular profile, with parameter second. -/
noncomputable def velocity (h τ : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Q h τ p.1 ^ (-A h) * F (p.2 / sqrt (Q h τ p.1), eta h τ p.1)

theorem Q_pos {h τ} (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ) z :
    0 < Q h τ z :=
  (SimilarityCoordinates.coordinateQ_spec (by linarith) (by linarith) (p := (τ, z)) hτ).1

theorem eta_mem {h τ} (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ) z :
    eta h τ z ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 (SimilarityCoordinates.coordinateEta_abs_lt_one
    (by linarith) (by linarith) (p := (τ, z)) hτ)

theorem diffusion_identity {h τ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hτ : 0 < τ) z : 1 - eta h τ z ^ 2 = τ / Q h τ z := by
  have he := SimilarityCoordinates.tau_coordinate_identity
    (by linarith : 0 < 2 * h) (by linarith : 2 * h < 1) (p := (τ, z)) hτ
  apply (eq_div_iff (Q_pos hh hh1 hτ z).ne').2
  simpa [Q, eta, mul_comm] using he.symm

/-- Every interior profile parameter is realized at a physical point with
`q=1`, namely `t=eta^2` and `z=eta`. -/
theorem normalized_coordinates {h e} (hh : 0 < h) (hh1 : h < 1 / 2)
    (he : e ∈ Ioo (-1 : ℝ) 1) :
    e ^ 2 < 1 ∧ Q h (1 - e ^ 2) e = 1 ∧ eta h (1 - e ^ 2) e = e := by
  have hτ : 0 < 1 - e ^ 2 := by simp [mul_pos]; grind [mul_pos]
  have hq : Q h (1 - e ^ 2) e = 1 :=
    (SimilarityCoordinates.eq_coordinateQ (by linarith : 0 < 2 * h)
      (by linarith : 2 * h < 1) (p := (1 - e ^ 2, e)) hτ zero_lt_one
      (by simp [SimilarityCoordinates.forwardScalar])).symm
  refine ⟨by linarith, hq, ?_⟩
  change e / Q h (1 - e ^ 2) e ^ ((1 - 2 * h) / 2) = e
  rw [hq, one_rpow, div_one]

theorem Q_contDiff {h τ} (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ) :
    ContDiff ℝ ∞ (Q h τ) := by
  apply contDiff_iff_contDiffAt.2
  intro z
  exact (SimilarityCoordinates.coordinateQ_smooth (by linarith) (by linarith)
    (p := (τ, z)) hτ).comp z (contDiffAt_const.prodMk contDiffAt_id)

theorem eta_contDiff {h τ} (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ) :
    ContDiff ℝ ∞ (eta h τ) := by
  apply contDiff_iff_contDiffAt.2
  intro z
  exact (SimilarityCoordinates.coordinateEta_smooth (by linarith) (by linarith)
    (p := (τ, z)) hτ).comp z (contDiffAt_const.prodMk contDiffAt_id)

theorem velocity_contDiff {h τ} (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ)
    {F} (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ioo (-1 : ℝ) 1)) :
    ContDiff ℝ ∞ (velocity h τ F) := by
  apply contDiff_iff_contDiffAt.2
  intro p
  have hq := ((Q_contDiff hh hh1 hτ).comp contDiff_fst).contDiffAt (x := p)
  have hη := ((eta_contDiff hh hh1 hτ).comp contDiff_fst).contDiffAt (x := p)
  exact (hq.rpow_const_of_ne (Q_pos hh hh1 hτ p.1).ne').mul
    ((hF.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, eta_mem hh hh1 hτ p.1⟩)).comp p ((contDiffAt_snd.div (hq.sqrt (Q_pos hh hh1 hτ p.1).ne') (sqrt_pos.2 (Q_pos hh hh1 hτ p.1)).ne' : ContDiffAt ℝ ∞ (fun p => p.2 / sqrt (Q h τ p.1)) p).prodMk hη))

theorem velocity_commonExterior {h τ C B}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ) (hB : 0 < B)
    {F}
    (he : ∀ eta ∈ Ioo (-1 : ℝ) 1, ∀ R, B ≤ R →
      F (R, eta) = heatCarrier h C (1 - eta ^ 2) R) :
    CommonExterior (velocity h τ F) (heatCarrier h C τ) := by
  intro z
  let Bz := B * sqrt (Q h τ z) + 1
  have hBz : 0 < Bz := by dsimp [Bz]; positivity
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 ((continuous_const.mul (continuous_sqrt.comp (Q_contDiff hh hh1 hτ).continuous) : Continuous (fun y => B * sqrt (Q h τ y))).continuousAt.eventually (gt_mem_nhds (by dsimp [Bz]; linarith)) : ∀ᶠ y in 𝓝 z, B * sqrt (Q h τ y) < Bz)
  refine ⟨ε, Bz, hε, hBz, ?_⟩
  intro y hy r hr
  have hq := Q_pos hh hh1 hτ y
  have hR : B ≤ r / sqrt (Q h τ y) := by
    apply (le_div_iff₀ (sqrt_pos.2 hq)).2
    exact (hεs hy).le.trans hr
  rw [velocity, he _ (eta_mem hh hh1 hτ y) _ hR]
  exact (fun (h C : ℝ) {q τ ν r : ℝ} (hq : 0 < q) (hr : 0 < r)
      (hν : ν = τ / q) ↦ show q ^ (-A h) * heatCarrier h C ν (r / sqrt q) = heatCarrier h C τ r by
      have hp : (r / sqrt q) ^ 2 / 2 = (r ^ 2 / 2) / q := by
        rw [div_pow, sq_sqrt hq.le]
        ring
      have hA : RadialHeatProfile.spatialExponent (1 + h) = -A h := by
        unfold RadialHeatProfile.spatialExponent A
        ring
      have hs : 0 < r ^ 2 / 2 := by positivity
      simp [heatCarrier, RadialHeatProfile.radialProfile,
        RadialHeatProfile.spatialProfile, hA, hp, hν,
        ParametricHeatTail.heat_ratio_physical hq hs]
      rw [div_rpow hs.le hq.le]
      field_simp [(rpow_pos_of_pos hq (-A h)).ne']) h C hq (hBz.trans_le hr) (diffusion_identity hh hh1 hτ y)

noncomputable def radialDifference (h C : ℝ) (F : ℝ × ℝ → ℝ) (eta r : ℝ) : ℝ :=
  r ^ 2 * (F (r, eta) - referencePower h C r)

noncomputable def profileMoment (h C : ℝ) (F : ℝ × ℝ → ℝ) (eta : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), radialDifference h C F eta r

theorem physical_difference_scaling {h τ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hτ : 0 < τ) C F z r :
    r ^ 2 * (velocity h τ F (z, r) - referencePower h C r) =
      (Q h τ z * Q h τ z ^ (-A h)) *
        radialDifference h C F (eta h τ z) (r / sqrt (Q h τ z)) := by
  have hq := Q_pos hh hh1 hτ z
  rw [← (fun (h C : ℝ) {q : ℝ} (hq : 0 < q) r ↦ show q ^ (-A h) * referencePower h C (r / sqrt q) = referencePower h C r by
      have hp : (r / sqrt q) ^ 2 / 2 = (r ^ 2 / 2) / q := by
        rw [div_pow, sq_sqrt hq.le]
        ring
      rw [referencePower, referencePower, hp,
        div_rpow (by positivity) hq.le]
      field_simp [(rpow_pos_of_pos hq (-A h)).ne']) h C hq r]
  simp [velocity, radialDifference, div_pow, sq_sqrt hq.le]
  field_simp [hq.ne']

/-! ## Integrability at the axis and at infinity -/

theorem weighted_referencePower h C {r} (hr : 0 < r) :
    r ^ 2 * referencePower h C r = C * (2 : ℝ) ^ A h * r ^ (1 - 2 * h) := by
  unfold referencePower
  rw [div_rpow (sq_nonneg r) (by norm_num), rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    div_inv_eq_mul, ← rpow_natCast_mul hr.le]
  calc
    _ = C * (2 : ℝ) ^ A h * (r ^ (2 : ℝ) * r ^ ((2 : ℕ) * -A h)) := by
      rw [rpow_two]
      ring
    _ = _ := by
      rw [← rpow_add hr]
      congr 2
      unfold A
      norm_num
      ring

theorem weighted_referencePower_nonneg_radius {h} (hh1 : h < 1 / 2)
    C {r} (hr : 0 ≤ r) :
    r ^ 2 * referencePower h C r = C * (2 : ℝ) ^ A h * r ^ (1 - 2 * h) := by grind [zero_rpow, weighted_referencePower]

theorem radialDifference_continuousOn {h C} {F}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ioo (-1 : ℝ) 1)) {eta}
    (hη : eta ∈ Ioo (-1 : ℝ) 1) :
    ContinuousOn (radialDifference h C F eta) (Ioi 0) := by
  have hf : Continuous (fun r => F (r, eta)) := hF.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _, hη⟩)
  intro r hr
  have hrp : 0 < r := hr
  exact ((continuousAt_id.pow 2).mul (hf.continuousAt.sub (continuousAt_const.mul (((continuousAt_id.pow 2).div_const 2).rpow_const (Or.inl (by positivity : r ^ 2 / 2 ≠ 0))) : ContinuousAt (referencePower h C) r))).continuousWithinAt

theorem radialDifference_integrable_near_axis {h C B} (hh1 : h < 1 / 2)
    {F} (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ioo (-1 : ℝ) 1))
    {eta} (hη : eta ∈ Ioo (-1 : ℝ) 1) :
    IntegrableOn (radialDifference h C F eta) (Icc 0 B) := by
  have hf : Continuous (fun r => F (r, eta)) :=
    hF.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _, hη⟩)
  have hp : ContinuousOn (fun r => C * (2 : ℝ) ^ A h * r ^ (1 - 2 * h)) (Icc 0 B) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith)))
  have hc : IntegrableOn
      (fun r => r ^ 2 * F (r, eta) - C * (2 : ℝ) ^ A h * r ^ (1 - 2 * h)) (Icc 0 B) :=
    (((continuous_id.pow 2).mul hf).continuousOn.sub hp).integrableOn_Icc
  apply hc.congr_fun _ measurableSet_Icc
  intro r hr
  change r ^ 2 * F (r, eta) - C * (2 : ℝ) ^ A h * r ^ (1 - 2 * h) = _
  rw [← weighted_referencePower_nonneg_radius hh1 C hr.1]
  unfold radialDifference
  ring

theorem weighted_heat_difference_bound {h ν r} (hh : 0 < h) (hν : ν ∈ Icc (0 : ℝ) 1)
    (hr : 0 < r) C :
    |r ^ 2 * (heatCarrier h C ν r - referencePower h C r)| ≤
      (4 * |C| * (2 : ℝ) ^ A h * h * (1 + h)) * r ^ (-1 - 2 * h) := by
  have hs : 0 < r ^ 2 / 2 := by positivity
  have hν0 : 0 ≤ ν := hν.1
  have hz : 0 ≤ 2 * ν / (r ^ 2 / 2) := by positivity
  have hH := RadialHeatProfile.profile_h_sub_one_bound hh hz
  have he : r ^ 2 * (heatCarrier h C ν r - referencePower h C r) =
      (r ^ 2 * referencePower h C r) *
        (RadialHeatProfile.profile (1 + h) (2 * ν / (r ^ 2 / 2)) - 1) := by
    have hA : RadialHeatProfile.spatialExponent (1 + h) = -A h := by
      unfold RadialHeatProfile.spatialExponent A
      ring
    simp [heatCarrier, RadialHeatProfile.radialProfile,
      RadialHeatProfile.spatialProfile, hA, referencePower]
    ring
  rw [he, weighted_referencePower h C hr, abs_mul, abs_mul, abs_mul,
    abs_of_pos (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _),
    abs_of_pos (rpow_pos_of_pos hr _)]
  calc
    _ ≤ |C| * (2 : ℝ) ^ A h * r ^ (1 - 2 * h) *
        (h * (1 + h) * (2 * ν / (r ^ 2 / 2))) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    _ ≤ |C| * (2 : ℝ) ^ A h * r ^ (1 - 2 * h) *
        (h * (1 + h) * (2 * 1 / (r ^ 2 / 2))) := by gcongr; exact hν.2
    _ = (4 * |C| * (2 : ℝ) ^ A h * h * (1 + h)) * (r ^ (1 - 2 * h) / r ^ 2) := by ring
    _ = _ := by
      rw [← rpow_two, ← rpow_sub hr]
      congr 2
      ring

theorem radialDifference_integrable {h C B} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hB : 0 < B) {F}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ioo (-1 : ℝ) 1))
    (he : ∀ eta ∈ Ioo (-1 : ℝ) 1, ∀ R, B ≤ R →
      F (R, eta) = heatCarrier h C (1 - eta ^ 2) R)
    {eta} (hη : eta ∈ Ioo (-1 : ℝ) 1) :
    IntegrableOn (radialDifference h C F eta) (Ioi 0) := by
  apply ((radialDifference_integrable_near_axis hh1 hF hη).union (show IntegrableOn (radialDifference h C F eta) (Ioi B) by
      apply ((integrableOn_Ioi_rpow_of_lt (a := -1 - 2 * h) (by linarith) hB).const_mul
        (4 * |C| * (2 : ℝ) ^ A h * h * (1 + h))).mono'
          (((radialDifference_continuousOn hF hη).mono (Ioi_subset_Ioi hB.le)).aestronglyMeasurable
            measurableSet_Ioi)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [norm_eq_abs, radialDifference, he eta hη r hr.le]
      exact weighted_heat_difference_bound hh (ParametricHeatTail.diffusion_mem ⟨hη.1.le, hη.2.le⟩ : 1 - eta ^ 2 ∈ Icc (0 : ℝ) 1) (hB.trans hr) C)).mono_set
  intro r hr
  by_cases hb : r ≤ B
  · exact Or.inl ⟨hr.le, hb⟩
  · exact Or.inr (lt_of_not_ge hb)

theorem physical_axial_viscosity_moment_zero {h τ C B}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ) (hB : 0 < B)
    {F}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ioo (-1 : ℝ) 1))
    (he : ∀ eta ∈ Ioo (-1 : ℝ) 1, ∀ R, B ≤ R →
      F (R, eta) = heatCarrier h C (1 - eta ^ 2) R)
    (hm : ∀ eta ∈ Ioo (-1 : ℝ) 1, profileMoment h C F eta = 0) z :
    IntegrableOn (fun r => r ^ 2 * iteratedDeriv 2 (fun y => velocity h τ F (y, r)) z) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), r ^ 2 * iteratedDeriv 2 (fun y => velocity h τ F (y, r)) z) = 0 := by
  have axial_viscosity_moment_zero {u : ℝ × ℝ → ℝ} {reference tail : ℝ → ℝ}
      (hu : ContDiff ℝ ∞ u) (he : CommonExterior u tail)
      (hi : ∀ z, IntegrableOn (fun r => r ^ 2 * (u (z, r) - reference r)) (Ioi 0))
      (hm : ∀ z, renormalizedMoment u reference z = 0) (z : ℝ) :
      IntegrableOn (fun r => r ^ 2 * iteratedDeriv 2 (fun y => u (y, r)) z) (Ioi 0) ∧
        (∫ r in Ioi (0 : ℝ), r ^ 2 * iteratedDeriv 2 (fun y => u (y, r)) z) = 0 := by
    have renormalized_moment_derivative {u : ℝ × ℝ → ℝ} {reference tail : ℝ → ℝ}
        (hu : ContDiff ℝ ∞ u) (he : CommonExterior u tail)
        (hi : ∀ z, IntegrableOn (fun r => r ^ 2 * (u (z, r) - reference r)) (Ioi 0))
        (n : ℕ) (hn : 0 < n) (z : ℝ) :
        IntegrableOn (fun r => r ^ 2 * iteratedDeriv n (fun y => u (y, r)) z) (Ioi 0) ∧
          iteratedDeriv n (renormalizedMoment u reference) z =
            ∫ r in Ioi (0 : ℝ), r ^ 2 * iteratedDeriv n (fun y => u (y, r)) z := by
      have hc := centered_contDiff hu (0 : ℝ)
      have hs := centered_support he (0 : ℝ)
      have centered_jet {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (z0 : ℝ)
          (n : ℕ) (hn : 0 < n) (z r : ℝ) :
          parameterJet (centered u z0) n (z, r) =
            r ^ 2 * iteratedDeriv n (fun y => u (y, r)) z := by
        have hc : ContDiff ℝ ∞ (fun y => u (y, r)) := hu.comp (contDiff_id.prodMk contDiff_const)
        change iteratedDeriv n (fun y => r ^ 2 * (u (y, r) - u (z0, r))) z = _
        rw [iteratedDeriv_const_mul _ ((hc.sub contDiff_const).contDiffAt.of_le (nat_le_infty n))]
        congr 1
        rw [(show (fun y => u (y, r) - u (z0, r)) = fun y => -u (z0, r) + u (y, r) by grind), iteratedDeriv_const_add hn]
      have hj : (fun r => parameterJet (centered u 0) n (z, r)) =
          (fun r => r ^ 2 * iteratedDeriv n (fun y => u (y, r)) z) :=
        funext fun r => centered_jet hu 0 n hn z r
      have parameterJet_integrable {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
          (hs : LocallyUniformSupport F) (n : ℕ) (z : ℝ) :
          IntegrableOn (fun r => parameterJet F n (z, r)) (Ioi 0) := by
        obtain ⟨ε, hε, b, hb, hC⟩ := supported_locally_dominated hF hs n z
        exact hb.mono' (parameterJet_measurable hF n z)
          (hC.mono fun r hr => hr z (Metric.mem_ball_self hε))
      refine ⟨by rw [← hj]; exact parameterJet_integrable hc hs n z, ?_⟩
      have hm : renormalizedMoment u reference = fun y =>
          renormalizedMoment u reference 0 + ∫ r in Ioi (0 : ℝ), centered u 0 (y, r) := by
        funext y
        have hD : (fun r => centered u 0 (y, r)) = fun r =>
            r ^ 2 * (u (y, r) - reference r) - r ^ 2 * (u (0, r) - reference r) := by
          funext r
          unfold centered
          ring
        rw [hD, integral_sub (hi y) (hi 0)]
        unfold renormalizedMoment
        ring
      have iteratedDeriv_integral_supported {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
          (hs : LocallyUniformSupport F) (n : ℕ) (z : ℝ) :
          iteratedDeriv n (fun y => ∫ r in Ioi (0 : ℝ), F (y, r)) z =
            ∫ r in Ioi (0 : ℝ), parameterJet F n (z, r) := SmoothParameterIntegral.iteratedDeriv_integral
          (Eventually.of_forall fun r => hF.comp (contDiff_id.prodMk contDiff_const))
          (parameterJet_measurable hF) (supported_locally_dominated hF hs) n z
      rw [hm, iteratedDeriv_const_add hn,
        iteratedDeriv_integral_supported hc hs n z, hj]
    obtain ⟨hI, hd⟩ := renormalized_moment_derivative hu he hi 2 (by norm_num) z
    refine ⟨hI, hd.symm.trans ?_⟩
    rw [show renormalizedMoment u reference = (fun _ => 0) from funext hm,
      iteratedDeriv_zero_function]
  apply axial_viscosity_moment_zero (reference := referencePower h C)
    (velocity_contDiff hh hh1 hτ hF) (velocity_commonExterior hh hh1 hτ hB he)
  · exact (fun {h τ C : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
        (hτ : 0 < τ) {F : ℝ × ℝ → ℝ}
        (hi : ∀ eta ∈ Ioo (-1 : ℝ) 1, IntegrableOn (radialDifference h C F eta) (Ioi 0))
        z ↦ show IntegrableOn (fun r => r ^ 2 * (velocity h τ F (z, r) - referencePower h C r)) (Ioi 0) by
        have hq := Q_pos hh hh1 hτ z
        have hc : IntegrableOn (fun r => radialDifference h C F (eta h τ z)
            (r / sqrt (Q h τ z))) (Ioi 0) := by
          simpa [div_eq_mul_inv] using
            (integrableOn_Ioi_comp_mul_right_iff (radialDifference h C F (eta h τ z)) 0
              (inv_pos.2 (sqrt_pos.2 hq))).2 (by simpa [zero_mul] using hi _ (eta_mem hh hh1 hτ z))
        apply (hc.const_mul (Q h τ z * Q h τ z ^ (-A h))).congr
        filter_upwards with r
        exact (physical_difference_scaling hh hh1 hτ C F z r).symm) hh hh1 hτ
        (fun eta hη => radialDifference_integrable hh hh1 hB hF he hη)
  · intro y
    rw [(fun {h τ : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
      (hτ : 0 < τ) C F z ↦ show renormalizedMoment (velocity h τ F) (referencePower h C) z =
        Q h τ z ^ (1 - h) * profileMoment h C F (eta h τ z) by
        have hq := Q_pos hh hh1 hτ z
        have he : (fun r => r ^ 2 * (velocity h τ F (z, r) - referencePower h C r)) =
            (fun r => (Q h τ z * Q h τ z ^ (-A h)) *
              radialDifference h C F (eta h τ z) (r / sqrt (Q h τ z))) :=
          funext (physical_difference_scaling hh hh1 hτ C F z)
        rw [renormalizedMoment, he, integral_const_mul]
        have hA := integral_comp_mul_right_Ioi (radialDifference h C F (eta h τ z)) 0
          (inv_pos.2 (sqrt_pos.2 hq))
        simp [inv_inv, smul_eq_mul, ← div_eq_mul_inv, zero_div] at hA
        rw [hA]
        have hp : Q h τ z * Q h τ z ^ (-A h) * sqrt (Q h τ z) = Q h τ z ^ (1 - h) := by
          calc
            _ = Q h τ z ^ (1 : ℝ) * Q h τ z ^ (-A h) * Q h τ z ^ (1 / 2 : ℝ) := by
              rw [rpow_one, sqrt_eq_rpow]
            _ = Q h τ z ^ ((1 + -A h) + 1 / 2) := by rw [rpow_add hq, rpow_add hq]
            _ = _ := by congr 1; unfold A; ring
        rw [← mul_assoc, hp]
        rfl) hh hh1 hτ C F y, hm _ (eta_mem hh hh1 hτ y), mul_zero]

/-! ## The nominal `X`-moment and the literal physical velocity -/

theorem squareHalf_image : (fun r : ℝ => r ^ 2 / 2) '' Ioi 0 = Ioi 0 := by
  ext X
  constructor
  · aesop
  · intro hX
    refine ⟨sqrt (2 * X), sqrt_pos.2 (mul_pos (by norm_num) hX), ?_⟩
    dsimp
    rw [sq_sqrt (show 0 ≤ 2 * X from mul_nonneg (by norm_num) hX.le)]
    ring

theorem squareHalf_injective : InjOn (fun r : ℝ => r ^ 2 / 2) (Ioi 0) := by
  intro r hr s hs h
  apply (sq_eq_sq₀ hr.le hs.le).1
  linarith

theorem squareHalf_derivative (r : ℝ) : HasDerivAt (fun r => r ^ 2 / 2) r r := by
  convert! ((hasDerivAt_id r).pow 2).div_const 2 using 1 ; simp

theorem profileMoment_eq_X_integral h C F eta :
    profileMoment h C F eta =
      ∫ X in Ioi (0 : ℝ), sqrt (2 * X) *
        (F (sqrt (2 * X), eta) - C * X ^ (-A h)) := by
  have hc := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r (_ : r ∈ Ioi (0 : ℝ)) => (squareHalf_derivative r).hasDerivWithinAt)
    squareHalf_injective
    (fun X => sqrt (2 * X) * (F (sqrt (2 * X), eta) - C * X ^ (-A h)))
  rw [squareHalf_image] at hc
  rw [hc]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [abs_of_pos hr, smul_eq_mul, show 2 * (r ^ 2 / 2) = r ^ 2 by ring,
    sqrt_sq hr.le]
  unfold radialDifference referencePower
  ring

noncomputable def xMoment (h C : ℝ) (E : ℝ × ℝ → ℝ) (eta : ℝ) : ℝ :=
  ∫ X in Ioi (0 : ℝ), sqrt (2 * X) * (E (X, eta) - C * X ^ (-A h))

theorem profileMoment_eq_xMoment h C {F E}
    (hFE : ∀ R, 0 < R → ∀ eta ∈ Ioo (-1 : ℝ) 1,
      F (R, eta) = E (R ^ 2 / 2, eta)) {eta} (hη : eta ∈ Ioo (-1 : ℝ) 1) :
    profileMoment h C F eta = xMoment h C E eta := by
  rw [profileMoment_eq_X_integral]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro X hX
  dsimp
  rw [hFE _ (sqrt_pos.2 (mul_pos (by norm_num) hX)) eta hη,
    sq_sqrt (show 0 ≤ 2 * X from mul_nonneg (by norm_num) hX.le), show 2 * X / 2 = X by ring]

noncomputable def profileVelocity (h τ : ℝ) (E : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Q h τ p.1 ^ (-A h) * E (p.2 ^ 2 / (2 * Q h τ p.1), eta h τ p.1)

noncomputable def uTheta (h : ℝ) (E : ℝ × ℝ → ℝ) (t r z : ℝ) : ℝ :=
  profileVelocity h (1 - t) E (z, r)

theorem velocity_eq_profileVelocity {h τ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hτ : 0 < τ) {F E}
    (hFE : ∀ R, 0 < R → ∀ eta ∈ Ioo (-1 : ℝ) 1,
      F (R, eta) = E (R ^ 2 / 2, eta)) {r} (hr : 0 < r) z :
    velocity h τ F (z, r) = profileVelocity h τ E (z, r) := by
  have hq := Q_pos hh hh1 hτ z
  have hp : (r / sqrt (Q h τ z)) ^ 2 / 2 = r ^ 2 / (2 * Q h τ z) := by
    rw [div_pow, sq_sqrt hq.le]
    ring
  rw [velocity, hFE _ (div_pos hr (sqrt_pos.2 hq)) _ (eta_mem hh hh1 hτ z), hp]
  rfl

/-- The only nominal input involving an integral is the original renormalized
moment itself. Its differentiated moment is derived, not assumed. -/
theorem physical_axial_viscosity_zero_of_X_profile {h τ C T}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ) (hT : 0 < T)
    {F E}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ioo (-1 : ℝ) 1))
    (hFE : ∀ R, 0 < R → ∀ eta ∈ Ioo (-1 : ℝ) 1,
      F (R, eta) = E (R ^ 2 / 2, eta))
    (he : ∀ eta ∈ Ioo (-1 : ℝ) 1, ∀ X, T ≤ X →
      E (X, eta) = C * X ^ (-A h) *
        RadialHeatProfile.profile (1 + h) (2 * (1 - eta ^ 2) / X))
    (hm : ∀ eta ∈ Ioo (-1 : ℝ) 1, xMoment h C E eta = 0) z :
    IntegrableOn (fun r => r ^ 2 * iteratedDeriv 2 (fun y => profileVelocity h τ E (y, r)) z) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), r ^ 2 * iteratedDeriv 2 (fun y => profileVelocity h τ E (y, r)) z) = 0 := by
  have hmF : ∀ eta ∈ Ioo (-1 : ℝ) 1, profileMoment h C F eta = 0 := by
    intro eta hη
    rw [profileMoment_eq_xMoment h C hFE hη, hm eta hη]
  obtain ⟨hi, hz⟩ := physical_axial_viscosity_moment_zero hh hh1 hτ
    (sqrt_pos.2 (mul_pos (by norm_num) hT)) hF (show ∀ eta ∈ Ioo (-1 : ℝ) 1, ∀ R, sqrt (2 * T) ≤ R →
      F (R, eta) = heatCarrier h C (1 - eta ^ 2) R by
        intro eta hη R hR
        have hRp : 0 < R := (sqrt_pos.2 (mul_pos (by norm_num) hT)).trans_le hR
        have hXT : T ≤ R ^ 2 / 2 := by
          have hs := sq_sqrt (show 0 ≤ 2 * T from mul_nonneg (by norm_num) hT.le)
          have hsq := sq_le_sq₀ (sqrt_nonneg (2 * T)) hRp.le
          linarith [(hsq.2 hR)]
        rw [hFE R hRp eta hη, he eta hη _ hXT]
        have hA : RadialHeatProfile.spatialExponent (1 + h) = -A h := by
          unfold RadialHeatProfile.spatialExponent A
          ring
        simp [heatCarrier, RadialHeatProfile.radialProfile, RadialHeatProfile.spatialProfile, hA]
        ring) hmF z
  have hfg : (fun r => r ^ 2 * iteratedDeriv 2 (fun y => velocity h τ F (y, r)) z) =ᵐ[
      volume.restrict (Ioi 0)]
      (fun r => r ^ 2 * iteratedDeriv 2 (fun y => profileVelocity h τ E (y, r)) z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hf : (fun y => velocity h τ F (y, r)) = fun y => profileVelocity h τ E (y, r) :=
      funext (velocity_eq_profileVelocity hh hh1 hτ hFE hr)
    rw [hf]
  exact ⟨hi.congr hfg, (integral_congr_ae hfg).symm.trans hz⟩

theorem uTheta_eq_similarity_pullback h E t r z :
    uTheta h E t r z = SimilarityProfile.pullback h (-A h) E (t, (r ^ 2 / 2, z)) := by
  unfold uTheta profileVelocity SimilarityProfile.pullback SimilarityProfile.inner
    SimilarityProfile.X SimilarityProfile.q SimilarityProfile.eta Q eta
  rw [(by ring : r ^ 2 / (2 * SimilarityCoordinates.coordinateQ (2 * h) (1 - t, z)) = (r ^ 2 / 2) / SimilarityCoordinates.coordinateQ (2 * h) (1 - t, z))]

/-! ## The reference normalization of the constructed outgoing schedule -/

noncomputable def outgoingPowerAmplitude (P : OutgoingProfile.Profile) (XR : ℝ) : ℝ :=
  OutgoingTail.powerConstant P.data * XR ^ A P.data.h

theorem outgoing_powerH P {XR X}
    (hXR : 0 < XR) (hX : 0 < X) :
    OutgoingDilation.powerH P XR X =
      sqrt (2 * X) * (outgoingPowerAmplitude P XR * X ^ (-A P.data.h)) := by
  rw [OutgoingDilation.powerH, OutgoingDilation.powerE_coefficient P XR X hXR hX]
  rfl

theorem outgoing_amplitude_eq_heat P {XR} (hXR : 0 < XR) :
    outgoingPowerAmplitude P XR =
      OutgoingDilation.carrierAmplitude P *
        OutgoingDilation.switchRadius P XR ^ HeatTailEdit.exponent P.data.h := by
  change OutgoingTail.powerConstant P.data * XR ^ A P.data.h =
    (OutgoingTail.powerConstant P.data * exp (-A P.data.h * HeatTailEdit.switchStart P.data)) *
      (XR * exp (HeatTailEdit.switchStart P.data)) ^ A P.data.h
  rw [mul_rpow hXR.le (exp_pos _).le, ← exp_mul]
  have he : exp (-A P.data.h * HeatTailEdit.switchStart P.data) *
      exp (HeatTailEdit.switchStart P.data * A P.data.h) = 1 := by
    rw [← exp_add, show -A P.data.h * HeatTailEdit.switchStart P.data +
      HeatTailEdit.switchStart P.data * A P.data.h = 0 by ring, exp_zero]
  calc
    _ = (OutgoingTail.powerConstant P.data * XR ^ A P.data.h) * 1 := by ring
    _ = _ := by rw [← he]; ring

theorem xMoment_eq_outgoing_reference P {XR} (hXR : 0 < XR)
    E eta :
    xMoment P.data.h (outgoingPowerAmplitude P XR) E eta =
      ∫ X in Ioi (0 : ℝ), sqrt (2 * X) * E (X, eta) - OutgoingDilation.powerH P XR X := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro X hX
  dsimp
  rw [outgoing_powerH P hXR hX]
  ring

noncomputable def heatThreshold (P : OutgoingProfile.Profile) (XR : ℝ) : ℝ :=
  OutgoingDilation.switchRadius P XR * exp 3

theorem heatThreshold_pos P {XR} (hXR : 0 < XR) :
    0 < heatThreshold P XR :=
  mul_pos (OutgoingDilation.switchRadius_pos P XR hXR) (exp_pos _)

theorem heated_exterior P {XR} (hXR : 0 < XR)
    c eta {X} (hX : heatThreshold P XR ≤ X) :
    HeatedOutgoing.E P XR c (X, eta) =
      outgoingPowerAmplitude P XR * X ^ (-A P.data.h) *
        RadialHeatProfile.profile (1 + P.data.h) (2 * (1 - eta ^ 2) / X) := by
  have hK := OutgoingDilation.switchRadius_pos P XR hXR
  have hXp := (heatThreshold_pos P hXR).trans_le hX
  have hB : exp 3 ≤ X / OutgoingDilation.switchRadius P XR := by simp_all [heatThreshold, mul_comm, le_div_iff₀]
  have hC : 3 ≤ log (X / OutgoingDilation.switchRadius P XR) := by grind [log_exp, log_le_log, exp_pos]
  have he := HeatedOutgoing.E_eventual_heat P XR c eta X hXR hXp (by linarith)
  rw [← outgoing_amplitude_eq_heat P hXR] at he
  have hA : RadialHeatProfile.spatialExponent (1 + P.data.h) = -A P.data.h := by
    unfold RadialHeatProfile.spatialExponent A
    ring
  rw [he]
  simp [RadialHeatProfile.spatialProfile, hA, ParametricHeatTail.diffusion]
  ring

/-- Specialization to the actual heated and compensated outgoing witness.
The remaining upstream conditions are precisely the nominal axis gluing and
its original reset moment, not an axial-viscosity moment or derivative bound. -/
theorem heated_nominal_axial_viscosity P
    {XR cost t} (w : HeatedOutgoing.CompensationWitness P XR cost)
    (hh1 : P.data.h < 1 / 2) (ht : t < 1) L
    {F E}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ioo (-1 : ℝ) 1))
    (hFE : ∀ R, 0 < R → ∀ eta ∈ Ioo (-1 : ℝ) 1,
      F (R, eta) = E (R ^ 2 / 2, eta))
    (hmatch : ∀ eta ∈ Ioo (-1 : ℝ) 1, ∀ X, L ≤ X →
      E (X, eta) = HeatedOutgoing.E P XR w.coefficients (X, eta))
    (hreset : ∀ eta ∈ Ioo (-1 : ℝ) 1,
      (∫ X in Ioi (0 : ℝ), sqrt (2 * X) * E (X, eta) - OutgoingDilation.powerH P XR X) =
      ∫ X in Ioi (0 : ℝ), HeatedOutgoing.H P XR w.coefficients (X, eta) -
        OutgoingDilation.powerH P XR X) z :
    IntegrableOn (fun r => r ^ 2 * deriv (deriv (uTheta P.data.h E t r)) z) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), r ^ 2 * deriv (deriv (uTheta P.data.h E t r)) z) = 0 := by
  let T := max L (heatThreshold P XR)
  have he : ∀ eta ∈ Ioo (-1 : ℝ) 1, ∀ X, T ≤ X →
      E (X, eta) = outgoingPowerAmplitude P XR * X ^ (-A P.data.h) *
        RadialHeatProfile.profile (1 + P.data.h) (2 * (1 - eta ^ 2) / X) := by
    intro eta hη X hX
    rw [hmatch eta hη X ((le_max_left _ _).trans hX)]
    exact heated_exterior P w.radius_pos w.coefficients eta ((le_max_right _ _).trans hX)
  have hm : ∀ eta ∈ Ioo (-1 : ℝ) 1, xMoment P.data.h (outgoingPowerAmplitude P XR) E eta = 0 := by
    intro eta hη
    rw [xMoment_eq_outgoing_reference P w.radius_pos, hreset eta hη]
    exact w.renormalized_zero eta ⟨hη.1.le, hη.2.le⟩
  unfold uTheta
  simpa [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
    physical_axial_viscosity_zero_of_X_profile P.data.h_pos hh1 (sub_pos.2 ht)
      ((heatThreshold_pos P w.radius_pos).trans_le (le_max_right _ _) : 0 < T) hF hFE he hm z

end NavierStokes.RenormalizedHeatMoment
