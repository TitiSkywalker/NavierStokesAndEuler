module

public import NavierStokes.PhysicalCoordinateBounds
public import NavierStokes.SpatialBorelExtension
public import NavierStokes.DiagonalJetBounds
public import NavierStokes.ProfileHistories
public import NavierStokes.SlowExpansionResidual
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Conv
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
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
public import Init.Omega.Logic
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
open Real

@[expose] public section

/-!
# Constructing the slow asymptotic base from smooth coefficient data

The cutoff-stage bounds are derived from compactness of actual derivatives on
a normalized coordinate set. They are not assumptions on the output series.
-/

noncomputable section

namespace NavierStokes.SlowBorelBase

open Set Filter Function
open scoped Topology ContDiff BigOperators

abbrev Inner := ℝ × ℝ
abbrev Chart := ℝ × Inner

noncomputable def scaleMap (q : ℝ) : Chart →L[ℝ] Chart :=
  SpatialBorelExtension.timeScale q

@[simp] theorem scaleMap_apply q y : scaleMap q y = (q * y.1, y.2) := rfl

noncomputable def localPower (b q : ℝ) : ℝ := SmoothCutoffs.cutoff (4 * (q - 1)) * q ^ b

theorem localPower_smooth b : ContDiff ℝ ∞ (localPower b) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : 0 < q
  · exact (((SmoothCutoffs.cutoff_contDiff).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt).mul
      (contDiffAt_id.rpow_const_of_ne hq.ne')
  · have hq' : q < 1 / 2 := by linarith
    exact contDiffAt_const.congr_of_eventuallyEq (show localPower b =ᶠ[𝓝 q] (fun _ => 0) by
        filter_upwards [Iio_mem_nhds hq'] with r hr
        change r < 1 / 2 at hr
        simp [localPower, SmoothCutoffs.cutoff_zero_of_one_le_abs (show 1 ≤ |4 * (r - 1)| by
            have := neg_le_abs (4 * (r - 1))
            linarith), zero_mul])

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def powerCoefficient (b : ℝ) (f : Inner → V) (y : Chart) : V := y.1 ^ b • f y.2

noncomputable def powerStage (c b : ℝ) (f : Inner → V) (y : Chart) : V :=
  SmoothCutoffs.scaledCutoff c y.1 • powerCoefficient b f y

noncomputable def template (c b : ℝ) (f : Inner → V) (y : Chart) : V :=
  SmoothCutoffs.cutoff (c * y.1) • (localPower b y.1 • f y.2)

noncomputable def jointTemplate (b : ℝ) (f : Inner → V) (z : ℝ × Chart) : V :=
  template z.1 b f z.2

theorem powerCoefficient_smoothAt {f : Inner → V} (hf : ContDiff ℝ ∞ f)
    b {y} (hy : 0 < y.1) : ContDiffAt ℝ ∞ (powerCoefficient b f) y :=
  (contDiffAt_fst.rpow_const_of_ne hy.ne').smul (hf.contDiffAt.comp y contDiffAt_snd)

theorem powerStage_smoothAt {f : Inner → V} (hf : ContDiff ℝ ∞ f)
    c b {y} (hy : 0 < y.1) : ContDiffAt ℝ ∞ (powerStage c b f) y :=
  ((SmoothCutoffs.scaledCutoff_contDiff c).comp contDiff_fst).contDiffAt.smul
    (powerCoefficient_smoothAt hf b hy)

theorem template_smooth {f : Inner → V} (hf : ContDiff ℝ ∞ f) c b :
    ContDiff ℝ ∞ (template c b f) :=
  (SmoothCutoffs.cutoff_contDiff.comp (contDiff_const.mul contDiff_fst)).smul
    (((localPower_smooth b).comp contDiff_fst).smul (hf.comp contDiff_snd))

theorem jointTemplate_smooth {f : Inner → V} (hf : ContDiff ℝ ∞ f) b :
    ContDiff ℝ ∞ (jointTemplate b f) :=
  (SmoothCutoffs.cutoff_contDiff.comp (contDiff_fst.mul contDiff_snd.fst)).smul
    (((localPower_smooth b).comp contDiff_snd.fst).smul (hf.comp contDiff_snd.snd))

/-- A compactness bound for actual normalized derivatives, uniform in every
active cutoff scale c∈[0,1]. No stage derivative estimate is supplied. -/
theorem exists_template_jet_bound {f : Inner → V} (hf : ContDiff ℝ ∞ f)
    b {K} (hK : IsCompact K) m :
    ∃ C, 0 < C ∧ ∀ c ∈ Icc (0 : ℝ) 1, ∀ w ∈ K,
      ‖iteratedFDeriv ℝ m (template c b f) (1, w)‖ ≤ C := by
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ (({1} : Set ℝ) ×ˢ K)) :=
    isCompact_Icc.prod (isCompact_singleton.prod hK)
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn ((jointTemplate_smooth hf b).continuous_iteratedFDeriv
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m) : Continuous (iteratedFDeriv ℝ m (jointTemplate b f))).continuousOn
  let C := max (D * ‖ContinuousLinearMap.inr ℝ ℝ Chart‖ ^ m) 0 + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro c hc w hw
  refine ((fun {f : Inner → V} hf
      (c b : ℝ) m y ↦ show ‖iteratedFDeriv ℝ m (template c b f) y‖ ≤
        ‖iteratedFDeriv ℝ m (jointTemplate b f) (c, y)‖ *
          ‖ContinuousLinearMap.inr ℝ ℝ Chart‖ ^ m by
      let L := ContinuousLinearMap.inr ℝ ℝ Chart
      let G : ℝ × Chart → V := fun z => jointTemplate b f (z + (c, 0))
      have hG : ContDiff ℝ ∞ G := (jointTemplate_smooth hf b).comp (contDiff_id.add contDiff_const)
      rw [(show template c b f = G ∘ L by
          funext z
          simp [G, L, jointTemplate, template]), L.iteratedFDeriv_comp_right hG y
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)]
      calc
        _ ≤ ‖iteratedFDeriv ℝ m G (L y)‖ * ∏ _, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ = _ := by rw [(show iteratedFDeriv ℝ m G (L y) =
          iteratedFDeriv ℝ m (jointTemplate b f) (c, y) by
            dsimp [G]
            rw [iteratedFDeriv_comp_add_right]
            simp [L])]; simp [L]) hf c b m (1, w)).trans ?_
  exact (mul_le_mul_of_nonneg_right (hD (c, (1, w)) ⟨hc, rfl, hw⟩)
      (pow_nonneg (norm_nonneg (ContinuousLinearMap.inr ℝ ℝ Chart)) m)).trans (by dsimp [C]; linarith [le_max_left (D * ‖ContinuousLinearMap.inr ℝ ℝ Chart‖ ^ m) 0])

/-- Jets in the chart obtained by freezing the scale at the evaluation point
and replacing q by q·s. The inner variables are left unscaled. -/
noncomputable def blownJet (m : ℕ) (F : Chart → V) (y : Chart) :=
  iteratedFDeriv ℝ m (F ∘ scaleMap y.1) (1, y.2)

theorem powerStage_scale_germ c b (f : Inner → V) {q}
    (hq : 0 < q) w :
    powerStage c b f ∘ scaleMap q =ᶠ[𝓝 (1, w)]
      (q ^ b • template (c * q) b f ·) := by
  have hp : ∀ᶠ y : Chart in 𝓝 (1, w), 0 < y.1 :=
    continuous_fst.continuousAt (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hl : ∀ᶠ y in 𝓝 (1, w), localPower b y.1 = y.1 ^ b :=
    ((show localPower b =ᶠ[𝓝 1] (fun q => q ^ b) by
        filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (by norm_num : 0 < (1 / 8 : ℝ))] with q hq
        simp [localPower, SmoothCutoffs.cutoff_one_of_abs_le (show |4 * (q - 1)| ≤ 1 / 2 by
            simp [Metric.mem_ball, dist_eq] at hq
            rw [abs_mul]
            norm_num
            linarith), one_mul])).comp_tendsto continuous_fst.continuousAt
  filter_upwards [hp, hl] with y hy hyl
  simp [comp_apply, scaleMap_apply, powerStage, powerCoefficient,
    SmoothCutoffs.scaledCutoff, template, hyl, mul_rpow hq.le hy.le, smul_smul]
  rw [← mul_assoc c q y.1]
  congr 1
  ring

theorem powerStage_germ c b (f : Inner → V) {q}
    (hq : 0 < q) w :
    powerStage c b f =ᶠ[𝓝 (q, w)]
      (fun y => q ^ b • template (c * q) b f (scaleMap q⁻¹ y)) := by
  filter_upwards [((powerStage_scale_germ c b f hq w).comp_tendsto (show Tendsto (scaleMap q⁻¹) (𝓝 (q, w)) (𝓝 (1, w)) by
      rw [← (show scaleMap q⁻¹ (q, w) = (1, w) by simp [hq.ne'])]
      exact (scaleMap q⁻¹).continuous.continuousAt))] with y hy
  simpa [comp_apply, scaleMap_apply, ← mul_assoc,
    mul_inv_cancel₀ hq.ne', one_mul, Prod.mk.eta] using hy

theorem powerStage_blown_bound {f : Inner → V} (hf : ContDiff ℝ ∞ f)
    c b {q C} (hq : 0 < q) w m
    (hb : ‖iteratedFDeriv ℝ m (template (c * q) b f) (1, w)‖ ≤ C) :
    ‖blownJet m (powerStage c b f) (q, w)‖ ≤ C * q ^ b := by
  unfold blownJet
  rw [((SolenoidalDiagonal.iteratedFDeriv_eventuallyEq
      (powerStage_scale_germ c b f hq w) m).self_of_nhds), iteratedFDeriv_const_smul_apply'
    ((template_smooth hf (c * q) b).contDiffAt.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))]
  rw [norm_smul (q ^ b : ℝ) (iteratedFDeriv ℝ m (template (c * q) b f) (1, w)),
    norm_of_nonneg (rpow_nonneg hq.le b)]
  exact (mul_le_mul_of_nonneg_left hb (rpow_nonneg hq.le b)).trans_eq (mul_comm _ _)

theorem powerStage_eventually_zero c b (f : Inner → V) {q}
    (hcq : 1 < c * q) w : powerStage c b f =ᶠ[𝓝 (q, w)] (fun _ => 0) := by
  filter_upwards [((SmoothCutoffs.scaledCutoff_eventually_zero
      (show 1 < |c * q| from hcq.trans_le (le_abs_self _))).comp_tendsto (continuous_fst.continuousAt :
      Tendsto (fun y => y.1) (𝓝 (q, w)) (𝓝 q)))] with y hy
  change SmoothCutoffs.scaledCutoff c y.1 = 0 at hy
  simp [powerStage, hy, zero_smul]

theorem powerStage_blown_zero c b (f : Inner → V) {q}
    (hcq : 1 < c * q) w m :
    blownJet m (powerStage c b f) (q, w) = 0 := by
  simpa [blownJet, comp_def, iteratedFDeriv_fun_zero, Pi.zero_apply] using ((SolenoidalDiagonal.iteratedFDeriv_eventuallyEq ((powerStage_eventually_zero c b f hcq w).comp_tendsto (show Tendsto (scaleMap q) (𝓝 (1, w)) (𝓝 (q, w)) by
      rw [← (show scaleMap q (1, w) = (q, w) by simp)]
      exact (scaleMap q).continuous.continuousAt)) m).self_of_nhds)

/-- The order-zero coefficient is kept uncut. This sequence contains only the
positive corrections, with a zero placeholder at index zero. -/
noncomputable def positiveCoefficient (h : ℝ) (f : ℕ → Inner → V) (j : ℕ) : Chart → V :=
  if j = 0 then (fun _ => 0) else powerCoefficient (2 * h * j) (f j)

noncomputable def slowStage (a : ℕ → ℕ) (h : ℝ) (f : ℕ → Inner → V) : ℕ → Chart → V :=
  SolenoidalDiagonal.cutStage (fun j => (a j : ℝ)) Prod.fst (positiveCoefficient h f)

noncomputable def positiveSum (a : ℕ → ℕ) (h : ℝ) (f : ℕ → Inner → V) : Chart → V :=
  SolenoidalDiagonal.potentialSum (fun j => (a j : ℝ)) Prod.fst (positiveCoefficient h f)

noncomputable def slowSum (a : ℕ → ℕ) (h : ℝ) (f : ℕ → Inner → V) (y : Chart) : V :=
  f 0 y.2 + positiveSum a h f y

noncomputable def cutPrefix (a : ℕ → ℕ) (h : ℝ) (f : ℕ → Inner → V)
    (J : ℕ) (y : Chart) : V :=
  f 0 y.2 + ∑ j ∈ Finset.range (J + 1), slowStage a h f j y

noncomputable def uncutPrefix (h : ℝ) (f : ℕ → Inner → V) (J : ℕ) (y : Chart) : V :=
  f 0 y.2 + ∑ j ∈ Finset.range (J + 1), positiveCoefficient h f j y

attribute [local simp] positiveCoefficient

@[simp] theorem slowStage_zero a h (f : ℕ → Inner → V) :
    slowStage a h f 0 = 0 := by
  funext y
  simp [slowStage, SolenoidalDiagonal.cutStage]

theorem slowStage_eq {j} (hj : j ≠ 0) a h
    (f : ℕ → Inner → V) : slowStage a h f j = powerStage (a j) (2 * h * j) (f j) := by
  funext y
  simp [slowStage, SolenoidalDiagonal.cutStage, positiveCoefficient, hj, ite_false,
    powerStage]

theorem positiveCoefficient_smoothAt {f : ℕ → Inner → V}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) h j {y} (hy : 0 < y.1) :
    ContDiffAt ℝ ∞ (positiveCoefficient h f j) y := by
  unfold positiveCoefficient
  split_ifs
  · exact contDiffAt_const
  · exact powerCoefficient_smoothAt (hf j) _ hy

theorem slowStage_smoothAt {f : ℕ → Inner → V}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) a h j
    {y} (hy : 0 < y.1) : ContDiffAt ℝ ∞ (slowStage a h f j) y :=
  SolenoidalDiagonal.cutStage_contDiffAt contDiffAt_fst
    (positiveCoefficient_smoothAt hf h · hy) j

/-- The quantitative properties proved by choosing the cutoff scales from the
actual coefficient derivatives. These are later reused without repeating the
compactness and numerical selection arguments. -/
structure AdmissibleScales (h : ℝ) (f : ℕ → Inner → V) (K : Set Inner)
    (a : ℕ → ℕ) : Prop where
  positive : ∀ j, 0 < a j
  doubling : ∀ j, 2 * a j ≤ a (j + 1)
  strictMono : StrictMono a
  ordinary : ∀ j, 1 ≤ j → ∀ m, m ≤ j + 2 → ∀ q, 0 < q → q ≤ 1 →
    ∀ w ∈ K, ‖iteratedFDeriv ℝ m (slowStage a h f j) (q, w)‖ ≤
      (1 / 2 : ℝ) ^ j * q ^ (h * j - m)
  blown : ∀ j, 1 ≤ j → ∀ m, m ≤ j + 2 → ∀ q, 0 < q → q ≤ 1 →
    ∀ w ∈ K, ‖blownJet m (slowStage a h f j) (q, w)‖ ≤
      (1 / 2 : ℝ) ^ j * q ^ (h * j)

/-- A single doubling schedule enforces every finite jet requirement in both
ordinary and rescaled coordinates. Its only analytic input is smoothness of
the individual coefficients on a fixed compact inner-coordinate set. -/
theorem exists_admissibleScales {f : ℕ → Inner → V}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) {h} (hh : 0 < h)
    {K} (hK : IsCompact K) B :
    ∃ a, B ≤ a 0 ∧ AdmissibleScales h f K a := by
  choose C hF hC using fun j m => exists_template_jet_bound (hf j) (2 * h * j) hK m
  obtain ⟨a, haB, hD, hE, hH, _, hG⟩ :=
    DiagonalScale.exists_diagonal_scales C (fun _ _ => 0) (2 * h * ·) (show ∀ j : ℕ, 1 ≤ j → 0 < 2 * h * j by
        intro j hj
        have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
        positivity) B
  have hB : ∀ j, 1 ≤ j → ∀ m, m ≤ j + 2 → ∀ q,
      0 < q → q ≤ 1 / (a j : ℝ) →
      C j m * q ^ (h * j) ≤ (1 / 2 : ℝ) ^ j := by
    intro j hj m hm q hq hqa
    simpa [DiagonalScale.logPowerWeight, rpow_zero, mul_one, (show 2 * h * (j : ℝ) / 2 = h * j by ring),
      abs_of_nonneg (mul_nonneg (hF j m).le (rpow_nonneg hq.le _))] using (hG j hj m hm q hq hqa)
  refine ⟨a, haB, hD, hE, hH, ?_, ?_⟩ <;> intro j hj m hm q hq hq1 w hw
  · rw [slowStage_eq (by omega)]
    by_cases hA : (a j : ℝ) * q ≤ 1
    · have hac : (0 : ℝ) < a j := by exact_mod_cast hD j
      have hqa : q ≤ 1 / (a j : ℝ) := (le_div_iff₀ hac).2 (by linarith)
      have ht := hC j m ((a j : ℝ) * q) ⟨mul_nonneg hac.le hq.le, hA⟩ w hw
      refine ((fun {f : Inner → V} hf
      (c b : ℝ) {q C : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hC : 0 ≤ C)
      w m
      (hb : ‖iteratedFDeriv ℝ m (template (c * q) b f) (1, w)‖ ≤ C) ↦ show ‖iteratedFDeriv ℝ m (powerStage c b f) (q, w)‖ ≤ C * q ^ (b - m) by
          let L := scaleMap q⁻¹
          have ht := template_smooth hf (c * q) b
          have hm : (m : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
          change ‖iteratedFDeriv ℝ m (powerStage c b f) (q, w)‖ ≤ _
          rw [((SolenoidalDiagonal.iteratedFDeriv_eventuallyEq
              (powerStage_germ c b f hq w) m).self_of_nhds)]
          change ‖iteratedFDeriv ℝ m (q ^ b • (template (c * q) b f ∘ L)) (q, w)‖ ≤ _
          rw [iteratedFDeriv_const_smul_apply ((ht.comp L.contDiff).contDiffAt.of_le hm),
            norm_smul (q ^ b : ℝ) (iteratedFDeriv ℝ m (template (c * q) b f ∘ L) (q, w)),
            norm_of_nonneg (rpow_nonneg hq.le b),
            L.iteratedFDeriv_comp_right ht (q, w) hm]
          rw [(show L (q, w) = (1, w) by simp [L, hq.ne'])]
          calc
            _ ≤ q ^ b * (‖iteratedFDeriv ℝ m (template (c * q) b f) (1, w)‖ *
                ∏ _, ‖L‖) := mul_le_mul_of_nonneg_left
              (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (rpow_nonneg hq.le b)
            _ = q ^ b * (‖iteratedFDeriv ℝ m (template (c * q) b f) (1, w)‖ * ‖L‖ ^ m) := by simp
            _ ≤ q ^ b * (C * (q⁻¹) ^ m) := mul_le_mul_of_nonneg_left
              (mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) (SpatialBorelExtension.norm_timeScale_le ((one_le_inv₀ hq).2 hq1) : ‖L‖ ≤ q⁻¹) m)
                (pow_nonneg (norm_nonneg _) m) hC) (rpow_nonneg hq.le b)
            _ = C * q ^ (b - m) := by
              rw [rpow_sub hq, rpow_natCast, inv_pow]
              ring) (hf j) (a j) (2 * h * j) hq hq1
        (hF j m).le w m ht).trans ?_
      rw [(show 2 * h * (j : ℝ) - m = h * j + (h * j - m) by ring), rpow_add hq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB j hj m hm q hq hqa)
        (rpow_nonneg hq.le _)
    · rw [(fun (c b : ℝ) f {q : ℝ}
            (hcq : 1 < c * q) w m ↦ show iteratedFDeriv ℝ m (powerStage c b f) (q, w) = 0 by
              simpa [iteratedFDeriv_fun_zero, Pi.zero_apply] using ((SolenoidalDiagonal.iteratedFDeriv_eventuallyEq
                  (powerStage_eventually_zero c b f hcq w) m).self_of_nhds)) (a j) (2 * h * j) (f j) (lt_of_not_ge hA) w m,
              norm_zero]
      positivity
  · rw [slowStage_eq (by omega)]
    by_cases hA : (a j : ℝ) * q ≤ 1
    · have hac : (0 : ℝ) < a j := by exact_mod_cast hD j
      refine (powerStage_blown_bound (hf j) (a j) (2 * h * j) hq w m (hC j m ((a j : ℝ) * q) ⟨mul_nonneg hac.le hq.le, hA⟩ w hw)).trans ?_
      rw [(show 2 * h * (j : ℝ) = h * j + h * j by ring), rpow_add hq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB j hj m hm q hq ((le_div_iff₀ hac).2 (by linarith) : q ≤ 1 / (a j : ℝ)))
        (rpow_nonneg hq.le _)
    · rw [powerStage_blown_zero (a j) (2 * h * j) (f j) (lt_of_not_ge hA) w m,
              norm_zero]
      positivity

theorem slowStage_locally_zero {a} (ha : StrictMono a)
    h (f : ℕ → Inner → V) {y} (hy : 0 < y.1) :
    ∃ N, ∀ᶠ z in 𝓝 y, ∀ j, N ≤ j → slowStage a h f j z = 0 :=
  SolenoidalDiagonal.eventually_zero_tail (SolenoidalDiagonal.realScales_tendsto ha)
    continuous_fst.continuousAt hy (positiveCoefficient h f)

theorem positiveSum_smoothAt {a} (ha : StrictMono a)
    {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j)) h
    {y} (hy : 0 < y.1) : ContDiffAt ℝ ∞ (positiveSum a h f) y :=
  SolenoidalDiagonal.potentialSum_contDiffAt (SolenoidalDiagonal.realScales_tendsto ha)
    hy contDiffAt_fst (positiveCoefficient_smoothAt hf h · hy)

theorem slowSum_smoothAt {a} (ha : StrictMono a)
    {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j)) h
    {y} (hy : 0 < y.1) : ContDiffAt ℝ ∞ (slowSum a h f) y :=
  ((hf 0).comp contDiff_snd).contDiffAt.add (positiveSum_smoothAt ha hf h hy)

theorem slowSum_smoothOn {a} (ha : StrictMono a)
    {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j)) h :
    ContDiffOn ℝ ∞ (slowSum a h f) {y | 0 < y.1} :=
  fun _ hy => (slowSum_smoothAt ha hf h hy).contDiffWithinAt

/-- A fixed stage keeps its full q^(2hj) order. Only the tail estimates spend
half this gain to absorb coefficient growth. -/
theorem exists_stage_blown_power_bound {f : ℕ → Inner → V}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) {K} (hK : IsCompact K)
    a h j m :
    ∃ C, 0 < C ∧ ∀ q, 0 < q → ∀ w ∈ K,
      ‖blownJet m (slowStage a h f j) (q, w)‖ ≤ C * q ^ (2 * h * j) := by
  obtain ⟨C, hC, hb⟩ := exists_template_jet_bound (hf j) (2 * h * j) hK m
  refine ⟨C, hC, fun q hq w hw => ?_⟩
  by_cases hj : j = 0
  · subst j
    simp [blownJet, slowStage_zero, comp_def, hC.le]
  rw [slowStage_eq hj]
  by_cases hA : (a j : ℝ) * q ≤ 1
  · grind [powerStage_blown_bound, mul_nonneg, Nat.cast_nonneg]
  · rw [powerStage_blown_zero (a j) (2 * h * j) (f j) (lt_of_not_ge hA) w m,
      norm_zero]
    positivity

/-- The normalized correction is O(q^(2h)) in every fixed blown-up jet.
This estimates derivatives of the actual sum; no bound on its tail is assumed. -/
theorem normalized_correction_bound {a} {h} (hh : 0 < h)
    {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    {K} (hK : IsCompact K) (ha : AdmissibleScales h f K a) m :
    ∃ C, 0 < C ∧ ∀ q, 0 < q → q ≤ 1 → ∀ w ∈ K,
      ‖blownJet m (fun y => slowSum a h f y - f 0 y.2) (q, w)‖ ≤ C * q ^ (2 * h) := by
  let J := max m 1
  choose C hC hCb using fun j => exists_stage_blown_power_bound hf hK a h j m
  let D := ∑ j ∈ Finset.range (J + 1), C j
  have hD : 0 ≤ D := Finset.sum_nonneg (fun j _ => (hC j).le)
  refine ⟨D + (1 / 2 : ℝ) ^ J, by positivity, ?_⟩
  intro q hq hq1 w hw
  let P : Chart → V := fun y => ∑ j ∈ Finset.range (J + 1), slowStage a h f j y
  rw [(show (fun y => slowSum a h f y - f 0 y.2) = positiveSum a h f by
      funext y
      simp [slowSum])]
  exact ((fun {F G : Chart → V} {q : ℝ} {w : Inner}
   (hF : ContDiffAt ℝ ∞ F (q, w)) (hG : ContDiffAt ℝ ∞ G (q, w)) ↦ show ‖blownJet m F (q, w)‖ ≤
   ‖blownJet m (fun y => F y - G y) (q, w)‖ + ‖blownJet m G (q, w)‖ by
      have hm : (m : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
      rw [(show blownJet m (fun y => F y - G y) (q, w) =
          blownJet m F (q, w) - blownJet m G (q, w) by
          have hA := fun_iteratedFDeriv_add_apply ((show ContDiffAt ℝ ∞ (F ∘ scaleMap q) (1, w) by
              apply ContDiffAt.comp
              · simpa [scaleMap_apply, mul_one] using hF
              · exact (scaleMap q).contDiff.contDiffAt).of_le hm) ((show ContDiffAt ℝ ∞ (G ∘ scaleMap q) (1, w) by
              apply ContDiffAt.comp
              · simpa [scaleMap_apply, mul_one] using hG
              · exact (scaleMap q).contDiff.contDiffAt).neg.of_le hm)
          rw [(show iteratedFDeriv ℝ m (-(G ∘ scaleMap q) ·) (1, w) =
              -iteratedFDeriv ℝ m (G ∘ scaleMap q) (1, w) by
              change iteratedFDeriv ℝ m (-(G ∘ scaleMap q)) (1, w) = _
              exact iteratedFDeriv_neg_apply)] at hA
          simpa [blownJet, comp_def, sub_eq_add_neg] using hA)]
      simpa [add_comm] using norm_le_insert' (blownJet m F (q, w)) (blownJet m G (q, w))) (positiveSum_smoothAt ha.strictMono hf h hq) (ContDiffAt.sum (fun j _ => slowStage_smoothAt hf a h j hq) : ContDiffAt ℝ ∞ P (q, w))).trans
    ((add_le_add (show ‖blownJet m (fun y => positiveSum a h f y - P y) (q, w)‖ ≤
      (1 / 2 : ℝ) ^ J * q ^ (2 * h) by
        have hb := (fun {a : ℕ → ℕ} {h : ℝ} (hh : 0 < h)
          {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j))
          {K : Set Inner} (ha : AdmissibleScales h f K a)
          {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {w : Inner} (hw : w ∈ K)
          (J m : ℕ) (hm : m ≤ J + 3) ↦ show ‖blownJet m (fun y => slowSum a h f y - cutPrefix a h f J y) (q, w)‖ ≤
            (1 / 2 : ℝ) ^ J * q ^ (h * (J + 1)) by
            have hB : scaleMap q (1, w) = (q, w) := by simp
            obtain ⟨N, hN⟩ := slowStage_locally_zero ha.strictMono h f hq (y := (q, w))
            simpa [slowSum, cutPrefix, positiveSum, SolenoidalDiagonal.potentialSum,
              slowStage, blownJet, comp_def, add_sub_add_left_eq_sub,
              sub_zero, Nat.cast_add, Nat.cast_one] using (DiagonalJetBounds.norm_tsum_sub_prefix_jet_le (⟨N, (show Tendsto (scaleMap q) (𝓝 (1, w)) (𝓝 (q, w)) by
                  rw [← hB]
                  exact (scaleMap q).continuous.continuousAt).eventually hN⟩ : ∃ N, ∀ᶠ z in 𝓝 (1, w), ∀ j, N ≤ j →
                    (slowStage a h f j ∘ scaleMap q) z = 0) (show ∀ j, ContDiffAt ℝ ∞ (slowStage a h f j ∘ scaleMap q) (1, w) by
                    intro j
                    apply ContDiffAt.comp
                    · rw [hB]
                      exact slowStage_smoothAt hf a h j hq
                    · exact (scaleMap q).contDiff.contDiffAt) (h * ·)
                  (fun i j hij =>
                      mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hh.le : Monotone (fun j : ℕ => h * j)) 0 q hq hq1 J m (fun j hj => by
                    simpa [sub_zero, blownJet] using ha.blown j (by omega) m (by omega) q hq hq1 w hw))) hh hf ha hq hq1 hw J m (by dsimp [J]; omega)
        rw [(show (fun y => slowSum a h f y - cutPrefix a h f J y) =
            (fun y => positiveSum a h f y - P y) by
            funext y
            simp [slowSum, cutPrefix, P, add_sub_add_left_eq_sub])] at hb
        refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        apply rpow_le_rpow_of_exponent_ge hq hq1
        have hJ : (1 : ℝ) ≤ J := by exact_mod_cast (le_max_right m 1)
        nlinarith only [hh, ha, hCb, hb, hJ]) (show ‖blownJet m P (q, w)‖ ≤ D * q ^ (2 * h) by
         rw [(fun {ι : Type} s (F : ι → Chart → V)
         {q : ℝ} {w : Inner} (hF : ∀ i ∈ s, ContDiffAt ℝ ∞ (F i) (q, w)) ↦ show blownJet m (∑ i ∈ s, F i ·) (q, w) =
         ∑ i ∈ s, blownJet m (F i) (q, w) by
             simpa [blownJet, comp_def, iteratedFDerivWithin_univ] using
               iteratedFDerivWithin_fun_sum_apply uniqueDiffOn_univ (mem_univ (1, w)) (show ∀ i ∈ s, ContDiffWithinAt ℝ m (F i ∘ scaleMap q) univ (1, w) by
                   intro i hi
                   apply ContDiffAt.contDiffWithinAt
                   apply ContDiffAt.of_le _ (ENat.natCast_le_of_coe_top_le_withTop le_rfl m : (m : WithTop ℕ∞) ≤ ∞)
                   apply ContDiffAt.comp
                   · simpa [scaleMap_apply, mul_one] using hF i hi
                   · exact (scaleMap q).contDiff.contDiffAt)) _ _ (fun j _ => slowStage_smoothAt hf a h j hq)]
         calc
           _ ≤ ∑ j ∈ Finset.range (J + 1), ‖blownJet m (slowStage a h f j) (q, w)‖ :=
             norm_sum_le _ _
           _ ≤ ∑ j ∈ Finset.range (J + 1), C j * q ^ (2 * h) := by
             apply Finset.sum_le_sum
             intro j hj
             by_cases hj0 : j = 0
             · subst j
               simp [slowStage_zero, blownJet, comp_def, Pi.zero_apply,
                 iteratedFDeriv_fun_zero, norm_zero]
               exact mul_nonneg (hC 0).le (rpow_nonneg hq.le _)
             · refine (hCb j q hq w hw).trans (mul_le_mul_of_nonneg_left ?_ (hC j).le)
               apply rpow_le_rpow_of_exponent_ge hq hq1
               have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
               nlinarith
           _ = D * q ^ (2 * h) := by rw [Finset.sum_mul])).trans_eq (by ring))

section PhysicalCoordinates

noncomputable def innerBox (lo hi : ℝ) : Set Inner := Icc lo hi ×ˢ Icc (-1) 1

theorem innerBox_isCompact lo hi : IsCompact (innerBox lo hi) :=
  isCompact_Icc.prod isCompact_Icc

noncomputable def physicalChart (h : ℝ) (p : Chart) : Chart :=
  (PhysicalCoordinateBounds.physicalQ (2 * h) p,
    (PhysicalCoordinateBounds.physicalX (2 * h) p,
      PhysicalCoordinateBounds.physicalEta (2 * h) p))

theorem physicalChart_smoothAt {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (hp : p.1 < 1) : ContDiffAt ℝ ∞ (physicalChart h) p := by
  have ha : 0 < 2 * h := by positivity
  have ha1 : 2 * h < 1 := by linarith
  exact (PhysicalCoordinateBounds.physicalQ_contDiffAt ha ha1 hp).prodMk
    ((PhysicalCoordinateBounds.physicalX_contDiffAt ha ha1 hp).prodMk
      (PhysicalCoordinateBounds.physicalEta_contDiffAt ha ha1 hp))

theorem physicalChart_positive {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (hp : p.1 < 1) : 0 < (physicalChart h p).1 :=
  PhysicalCoordinateBounds.physicalQ_pos (by positivity) (by linarith) hp

theorem physicalChart_inner_mem {h lo hi} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : Chart} (hp : p.1 < 1)
    (hX : PhysicalCoordinateBounds.physicalX (2 * h) p ∈ Icc lo hi) :
    (physicalChart h p).2 ∈ innerBox lo hi := by
  have he := PhysicalCoordinateBounds.physicalEta_abs_lt_one
    (by positivity : 0 < 2 * h) (by linarith : 2 * h < 1) hp
  exact ⟨hX, (abs_lt.1 he).1.le, (abs_lt.1 he).2.le⟩

theorem iteratedFDeriv_pair {E F G}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {x} {k : ℕ}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    iteratedFDeriv ℝ k (fun y => (f y, g y)) x =
      (iteratedFDeriv ℝ k f x).prod (iteratedFDeriv ℝ k g x) := by
  apply ContinuousMultilinearMap.ext
  intro v
  apply Prod.ext
  · exact (congrArg (· v) ((ContinuousLinearMap.fst ℝ F G).iteratedFDeriv_comp_left (hf.prodMk hg) le_rfl)).symm
  · exact (congrArg (· v) ((ContinuousLinearMap.snd ℝ F G).iteratedFDeriv_comp_left (hf.prodMk hg) le_rfl)).symm

/-- The actual similarity-coordinate map loses at most one q-power per
physical derivative, uniformly on a fixed bounded X range. -/
theorem physicalChart_jet_bound {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    lo hi n :
    ∃ C, 0 < C ∧ ∀ p, p.1 < 1 → (physicalChart h p).1 ≤ 1 →
      (physicalChart h p).2.1 ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n (physicalChart h) p‖ ≤ C * (physicalChart h p).1 ^ (-(n : ℝ)) := by
  have ha : 0 < 2 * h := by positivity
  have ha1 : 2 * h < 1 := by linarith
  obtain ⟨C, hC, hb⟩ := PhysicalCoordinateBounds.physical_coordinate_derivative_bounds
    ha ha1 lo hi 1 n
  refine ⟨C, hC, fun p hp hq1 hX => ?_⟩
  have hx := (PhysicalCoordinateBounds.physicalX_contDiffAt ha ha1 hp).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  have he := (PhysicalCoordinateBounds.physicalEta_contDiffAt ha ha1 hp).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  obtain ⟨bq, be, bx⟩ := hb p hp hq1 hX
  change ‖iteratedFDeriv ℝ n (fun y =>
    (PhysicalCoordinateBounds.physicalQ (2 * h) y,
      (PhysicalCoordinateBounds.physicalX (2 * h) y,
        PhysicalCoordinateBounds.physicalEta (2 * h) y))) p‖ ≤ _
  simp only [iteratedFDeriv_pair ((PhysicalCoordinateBounds.physicalQ_contDiffAt ha ha1 hp).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)) (hx.prodMk he), iteratedFDeriv_pair hx he, ContinuousMultilinearMap.opNorm_prod]
  exact max_le bq (max_le bx be)

end PhysicalCoordinates

section PhysicalProfiles

@[simp] theorem physicalChart_eq h p :
    physicalChart h p = (SimilarityProfile.q h p, SimilarityProfile.inner h p) := rfl

/-- Restoring a fixed leading q-power after summing the normalized data. -/
noncomputable def physicalProfile (a : ℕ → ℕ) (h b : ℝ) (f : ℕ → Inner → V)
    (p : Chart) : V := (physicalChart h p).1 ^ b • slowSum a h f (physicalChart h p)

theorem physicalProfile_smoothAt {a} (ha : StrictMono a) {h}
    (hh : 0 < h) (hh1 : h < 1 / 2) {f : ℕ → Inner → V}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) b {p} (hp : p.1 < 1) :
    ContDiffAt ℝ ∞ (physicalProfile a h b f) p := by
  have hc := physicalChart_smoothAt hh hh1 hp
  exact (hc.fst.rpow_const_of_ne (physicalChart_positive hh hh1 hp).ne').smul
    ((slowSum_smoothAt ha hf h (physicalChart_positive hh hh1 hp)).comp p hc)

theorem physicalProfile_smoothOn {a} (ha : StrictMono a) {h}
    (hh : 0 < h) (hh1 : h < 1 / 2) {f : ℕ → Inner → V}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) b :
    ContDiffOn ℝ ∞ (physicalProfile a h b f) (Iio 1 ×ˢ (univ : Set Inner)) :=
  fun _ hp => (physicalProfile_smoothAt ha hh hh1 hf b hp.1).contDiffWithinAt

noncomputable def coefficientWeight (a : ℕ → ℕ) (h q : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else SmoothCutoffs.scaledCutoff (a j) q * q ^ (2 * h * j)

/-- For a fixed positive q, a single finite set represents every coefficient
family, at every inner point. This is independent of the coefficient values. -/
theorem slowSum_finite_at_scale {a} (ha : StrictMono a) h
    {q} (hq : 0 < q) : ∃ N, ∀ f, ∀ w,
      slowSum a h f (q, w) = f 0 w +
        ∑ j ∈ Finset.range N, coefficientWeight a h q j * f j w := by
  obtain ⟨N, hN⟩ := SmoothCutoffs.scaledCutoffs_zero_on_common_neighborhood
    (fun j => (a j : ℝ)) (SolenoidalDiagonal.realScales_tendsto ha) hq
  refine ⟨N, fun f w => ?_⟩
  change f 0 w + ∑' j, slowStage a h f j (q, w) = _
  rw [tsum_eq_sum (s := Finset.range N) (fun j hj => by
    simp [slowStage, SolenoidalDiagonal.cutStage, hN j (Nat.le_of_not_gt (by simpa [Finset.mem_range] using hj) : N ≤ j) q (half_lt_self hq), zero_smul])]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hz : j = 0
  · subst j
    simp [coefficientWeight]
  · simp [slowStage, SolenoidalDiagonal.cutStage, positiveCoefficient, coefficientWeight,
      hz, ite_false, powerCoefficient, smul_eq_mul]
    ring

theorem hasDerivAt_physicalProfile_s {a} (ha : StrictMono a) {h}
    (hh : 0 < h) (hh1 : h < 1 / 2) {f}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) b {p} (hp : p.1 < 1) :
    HasDerivAt (fun s => physicalProfile a h b f (p.1, (s, p.2.2)))
      (physicalProfile a h (b - 1) (fun j => SimilarityProfile.partialX (f j)) p) p.2.1 := by
  have hq := SimilarityProfile.q_pos hh hh1 hp
  exact ((((fun {a : ℕ → ℕ} ha h
        {f : ℕ → Inner → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
        {q : ℝ} (hq : 0 < q) (X eta : ℝ) ↦ show HasDerivAt (fun x => slowSum a h f (q, (x, eta)))
          (slowSum a h (fun j => SimilarityProfile.partialX (f j)) (q, (X, eta))) X by
        obtain ⟨N, hN⟩ := slowSum_finite_at_scale ha h hq
        have hd : ∀ j, HasDerivAt (fun x => f j (x, eta))
            (SimilarityProfile.partialX (f j) (X, eta)) X := by
          intro j
          exact ((hf j).differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt X
            ((hasDerivAt_id X).prodMk (hasDerivAt_const X eta))
        convert! ((hd 0).add (HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.range N) =>
            (hd j).const_mul (coefficientWeight a h q j)))) using 1
        · funext x
          exact hN f (x, eta)
        · exact hN (fun j => SimilarityProfile.partialX (f j)) (X, eta)) ha h hf hq (SimilarityProfile.X h p)
      (SimilarityProfile.eta h p)).comp p.2.1 ((hasDerivAt_id _).div_const _ : HasDerivAt (· / SimilarityProfile.q h p)
      (1 / SimilarityProfile.q h p) p.2.1)).const_mul (SimilarityProfile.q h p ^ b)).congr_deriv (show SimilarityProfile.q h p ^ b *
      (slowSum a h (fun j => SimilarityProfile.partialX (f j))
        (SimilarityProfile.q h p, SimilarityProfile.inner h p) * (1 / SimilarityProfile.q h p)) =
      physicalProfile a h (b - 1) (fun j => SimilarityProfile.partialX (f j)) p by
      simp [physicalProfile, physicalChart_eq, smul_eq_mul,
        rpow_sub_one hq.ne']
      ring)

theorem partialS_physicalProfile {a} (ha : StrictMono a) {h}
    (hh : 0 < h) (hh1 : h < 1 / 2) {f}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) b {p : Chart} (hp : p.1 < 1) :
    AxisymmetricFields.partialS (physicalProfile a h b f) p =
      physicalProfile a h (b - 1) (fun j => SimilarityProfile.partialX (f j)) p := by
  have hc := (((physicalProfile_smoothAt ha hh hh1 hf b hp).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt p.2.1 ((hasDerivAt_const p.2.1 p.1).prodMk
    ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))
  exact hc.unique (hasDerivAt_physicalProfile_s ha hh hh1 hf b hp)

end PhysicalProfiles

section PoweredTails

noncomputable def physicalUncutPrefix (h b : ℝ) (f : ℕ → Inner → V) (J : ℕ)
    (p : Chart) : V := (physicalChart h p).1 ^ b • uncutPrefix h f J (physicalChart h p)

theorem uncutPrefix_smoothOn {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    h J : ContDiffOn ℝ ∞ (uncutPrefix h f J) {y | 0 < y.1} := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  apply ((hf 0).comp contDiff_snd).contDiffAt.add
  exact ContDiffAt.sum (fun j _ => positiveCoefficient_smoothAt hf h j hy)

theorem norm_smul_jet_le_on {F : Chart → ℝ} {G : Chart → V} {U}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    {p} (hp : p ∈ U) m :
    ‖iteratedFDeriv ℝ m (fun y => F y • G y) p‖ ≤
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i F p‖ * ‖iteratedFDeriv ℝ (m - i) G p‖ := by
  simpa [iteratedFDerivWithin_of_isOpen _ hU hp] using (norm_iteratedFDerivWithin_smul_le hF hG hU.uniqueDiffOn hp
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))

end PoweredTails

section LinearMaps

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem slowStage_map (L : V →L[ℝ] W) a h
    f j :
    slowStage a h (fun n w => L (f n w)) j = L ∘ slowStage a h f j := by
  funext y
  by_cases hj : j = 0
  · subst j
    simp
  · simp [slowStage, SolenoidalDiagonal.cutStage, hj,
      powerCoefficient]

theorem slowSum_map (L : V →L[ℝ] W) {a} (ha : StrictMono a)
    h f {y} (hy : 0 < y.1) :
    slowSum a h (fun n w => L (f n w)) y = L (slowSum a h f y) := by
  have hss : Summable (slowStage a h f · y) := (SolenoidalDiagonal.summable_cutStage
      (SolenoidalDiagonal.realScales_tendsto ha) continuous_fst.continuousAt hy
      (positiveCoefficient h f))
  change L (f 0 y.2) + ∑' j, slowStage a h (fun n w => L (f n w)) j y =
    L (f 0 y.2 + ∑' j, slowStage a h f j y)
  rw [L.map_add, L.map_tsum hss]
  congr 1
  apply tsum_congr
  intro j
  rw [slowStage_map]
  rfl

theorem norm_jet_map_le (L : V →L[ℝ] W) {F} {y : Chart}
    (hF : ContDiffAt ℝ ∞ F y) m :
    ‖iteratedFDeriv ℝ m (L ∘ F) y‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ m F y‖ := by
  rw [L.iteratedFDeriv_comp_left hF (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)]
  exact L.norm_compContinuousMultilinearMap_le _

theorem AdmissibleScales.map {a} {h} {f} {K}
    (ha : AdmissibleScales h f K a) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) :
    AdmissibleScales h (fun j w => L (f j w)) K a := by
  refine ⟨ha.positive, ha.doubling, ha.strictMono, ?_, ?_⟩ <;> intro j hj m hm q hq hq1 w hw <;> rw [slowStage_map]
  · exact (norm_jet_map_le L (slowStage_smoothAt hf a h j hq) m).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (ha.ordinary j hj m hm q hq hq1 w hw))
  · exact (norm_jet_map_le L (show ContDiffAt ℝ ∞ (slowStage a h f j ∘ scaleMap q) (1, w) by
          apply ContDiffAt.comp
          · simpa [scaleMap_apply, mul_one] using slowStage_smoothAt hf a h j (y := (q, w)) hq
          · exact (scaleMap q).contDiff.contDiffAt) m).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (ha.blown j hj m hm q hq hq1 w hw))

end LinearMaps

section BaseFields

/-- Smooth coefficient data before asymptotic summation. The radial and swirl
potentials below are constructed by actual integration from these data. -/
structure Coefficients where
  axial : ℕ → Inner → ℝ
  phi : ℕ → Inner → ℝ
  pressure : ℕ → Inner → ℝ
  stressTheta : ℕ → Inner → ℝ
  stressAxial : ℕ → Inner → ℝ

structure SmoothCoefficients (d : Coefficients) : Prop where
  axial : ∀ j, ContDiff ℝ ∞ (d.axial j)
  phi : ∀ j, ContDiff ℝ ∞ (d.phi j)
  pressure : ∀ j, ContDiff ℝ ∞ (d.pressure j)
  stressTheta : ∀ j, ContDiff ℝ ∞ (d.stressTheta j)
  stressAxial : ∀ j, ContDiff ℝ ∞ (d.stressAxial j)

noncomputable def globalRadialDomain : ProfileHistories.RadialDomain where
  carrier := univ
  isOpen := isOpen_univ
  scale_mem := by intro p hp t ht; trivial

theorem average_smooth {f : Inner → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (ProfileHistories.average f) := contDiffOn_univ.1 (ProfileHistories.average_smooth globalRadialDomain hf.contDiffOn)

theorem primitive_smooth {f : Inner → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (ProfileHistories.primitive f) := contDiffOn_univ.1 (ProfileHistories.primitive_smooth globalRadialDomain hf.contDiffOn)

theorem partialX_primitive {f : Inner → ℝ} (hf : ContDiff ℝ ∞ f) :
    SimilarityProfile.partialX (ProfileHistories.primitive f) = f := by
  funext w
  exact ProfileHistories.radialPartial_primitive globalRadialDomain hf.contDiffOn (mem_univ w)

abbrev Bundle := Fin 7 → ℝ

/-- One bundle forces one common cutoff schedule for the streams, angular
data, pressure, and both stress components. -/
noncomputable def coefficientBundle (C : ℝ) (d : Coefficients) (j : ℕ) (w : Inner) : Bundle :=
  ![ProfileHistories.average (d.axial j) w,
    -C⁻¹ * ProfileHistories.primitive (d.phi j) w,
    d.pressure j w, d.stressTheta j w, d.stressAxial j w, d.axial j w, d.phi j w]

theorem coefficientBundle_smooth {d} (hd : SmoothCoefficients d)
    C j : ContDiff ℝ ∞ (coefficientBundle C d j) := by
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact average_smooth (hd.axial j)
  · exact contDiff_const.mul (primitive_smooth (hd.phi j))
  · exact hd.pressure j
  · exact hd.stressTheta j
  · exact hd.stressAxial j
  · exact hd.axial j
  · exact hd.phi j

noncomputable def bundleComponent (C : ℝ) (d : Coefficients) (i : Fin 7) : ℕ → Inner → ℝ :=
  fun j w => coefficientBundle C d j w i

theorem bundleComponent_smooth {d} (hd : SmoothCoefficients d)
    C i j : ContDiff ℝ ∞ (bundleComponent C d i j) := contDiff_pi.1 (coefficientBundle_smooth hd C j) i

theorem admissible_component {a} {h C} {d}
    (hd : SmoothCoefficients d) {K}
    (ha : AdmissibleScales h (coefficientBundle C d) K a) i :
    AdmissibleScales h (bundleComponent C d i) K a := by
  apply ha.map (coefficientBundle_smooth hd C) (ContinuousLinearMap.proj i)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm v i

/-- H=S/s, with its smooth value at the axis provided by the radial average. -/
noncomputable def streamFactor (a : ℕ → ℕ) (h C : ℝ) (d : Coefficients) : Chart → ℝ :=
  physicalProfile a h (-CoordinateAlgebra.A h) (bundleComponent C d 0)

noncomputable def swirlPotential (a : ℕ → ℕ) (h C : ℝ) (d : Coefficients) : Chart → ℝ :=
  physicalProfile a h (1 / 2 - CoordinateAlgebra.A h) (bundleComponent C d 1)

noncomputable def integratedStream (a : ℕ → ℕ) (h C : ℝ) (d : Coefficients)
    (p : Chart) : ℝ := p.2.1 * streamFactor a h C d p

noncomputable def baseVelocity (a : ℕ → ℕ) (h C : ℝ) (d : Coefficients) :
    ProblemStatement.VelocityField :=
  AxisymmetricFields.velocity (streamFactor a h C d) (swirlPotential a h C d)

noncomputable def basePressure (a : ℕ → ℕ) (h C : ℝ) (d : Coefficients) :
    ProblemStatement.PressureField := fun z =>
  physicalProfile a h (-2 * CoordinateAlgebra.A h) (bundleComponent C d 2)
    (AxisymmetricFields.profilePoint z.1 z.2)

noncomputable def baseStressTheta (a : ℕ → ℕ) (h C : ℝ) (d : Coefficients) : Chart → ℝ :=
  physicalProfile a h (-CoordinateAlgebra.A h - 1 / 2) (bundleComponent C d 3)

noncomputable def baseStressAxial (a : ℕ → ℕ) (h C : ℝ) (d : Coefficients) : Chart → ℝ :=
  physicalProfile a h (-CoordinateAlgebra.A h - 1 / 2) (bundleComponent C d 4)

theorem baseVelocity_smooth {a} (ha : StrictMono a) {h}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d} (hd : SmoothCoefficients d) C :
    ContDiffOn ℝ ∞ (baseVelocity a h C d) (Iio 1 ×ˢ (univ : Set ProblemStatement.Space)) :=
  AxisymmetricFields.contDiffOn_velocity
    (physicalProfile_smoothOn ha hh hh1 (bundleComponent_smooth hd C 0) _)
    (physicalProfile_smoothOn ha hh hh1 (bundleComponent_smooth hd C 1) _) (by simp)

/-- Exact Cartesian incompressibility, including the axis, follows from the
actual curl of the asymptotically summed potentials. -/
theorem baseVelocity_divergence_zero {a} (ha : StrictMono a) {h}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d} (hd : SmoothCoefficients d) C
    {t} (ht : t < 1) x :
    ProblemStatement.spatialDivergence (baseVelocity a h C d) t x = 0 :=
  AxisymmetricFields.divergence_velocity_on
    ((physicalProfile_smoothOn ha hh hh1 (bundleComponent_smooth hd C 0) _).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    ((physicalProfile_smoothOn ha hh hh1 (bundleComponent_smooth hd C 1) _).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) ht x

end BaseFields

section CoefficientIdentification

theorem uncutPrefix_eq_sum h (f : ℕ → Inner → V) J y :
    uncutPrefix h f J y =
      ∑ j ∈ Finset.range (J + 1), powerCoefficient (2 * h * j) (f j) y := by
  induction J with
  | zero => simp [uncutPrefix, powerCoefficient]
  | succ J ih =>
      change f 0 y.2 + ∑ j ∈ Finset.range ((J + 1) + 1), positiveCoefficient h f j y = _
      rw [Finset.sum_range_succ, ← add_assoc]
      change uncutPrefix h f J y + positiveCoefficient h f (J + 1) y = _
      rw [ih]
      conv_rhs => rw [Finset.sum_range_succ]
      simp [positiveCoefficient, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]

/-- The uncut physical prefix is the same finite expansion used in the
explicit coefficient residual calculation. -/
theorem physicalUncutPrefix_eq_finiteProfile {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    b f J {p} (hp : p.1 < 1) :
    physicalUncutPrefix h b f J p = SlowExpansionResidual.finiteProfile J h b f p := by
  rw [physicalUncutPrefix, uncutPrefix_eq_sum]
  simp [physicalChart_eq, smul_eq_mul, Finset.mul_sum, SlowExpansionResidual.finiteProfile,
    SimilarityProfile.pullback, powerCoefficient]
  apply Finset.sum_congr rfl
  intro j hj
  rw [rpow_add (SimilarityProfile.q_pos hh hh1 hp)]
  rw [(show 2 * h * (j : ℝ) = SlowExpansionResidual.slowOrder h j by
      unfold SlowExpansionResidual.slowOrder
      ring)]
  ring

theorem slowSum_inner_mul {a} (ha : StrictMono a) h
    f (r : Inner → ℝ) {y} (hy : 0 < y.1) :
    slowSum a h (fun j w => r w * f j w) y = r y.2 * slowSum a h f y := by
  obtain ⟨N, hN⟩ := slowSum_finite_at_scale ha h hy
  rw [hN _ y.2, hN f y.2, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The integrated stream is literally the cut sum of q^(1−A+λj) times
the radial primitives, with its smooth axis factor retained. -/
theorem integratedStream_eq_primitive {a} (ha : StrictMono a) {h}
    (hh : 0 < h) (hh1 : h < 1 / 2) C d
    {p} (hp : p.1 < 1) :
    integratedStream a h C d p =
      physicalProfile a h (1 - CoordinateAlgebra.A h)
        (fun j => ProfileHistories.primitive (d.axial j)) p := by
  rw [(show (fun j => ProfileHistories.primitive (d.axial j)) =
      (fun j w => w.1 * ProfileHistories.average (d.axial j) w) by
      funext j w
      exact ProfileHistories.primitive_eq_mul_average _ _), physicalProfile, slowSum_inner_mul ha h _ _ (physicalChart_positive hh hh1 hp)]
  change p.2.1 * ((physicalChart h p).1 ^ (-CoordinateAlgebra.A h) *
    slowSum a h (fun j => ProfileHistories.average (d.axial j)) (physicalChart h p)) = _
  rw [physicalChart_eq]
  change p.2.1 * (SimilarityProfile.q h p ^ (-CoordinateAlgebra.A h) * _) =
    SimilarityProfile.q h p ^ (1 - CoordinateAlgebra.A h) *
      (SimilarityProfile.X h p * _)
  rw [show 1 - CoordinateAlgebra.A h = 1 + -CoordinateAlgebra.A h by ring,
    rpow_add (SimilarityProfile.q_pos hh hh1 hp), rpow_one]
  unfold SimilarityProfile.X
  field_simp [(SimilarityProfile.q_pos hh hh1 hp).ne']

theorem partialS_integratedStream {a} (ha : StrictMono a) {h}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d} (hd : SmoothCoefficients d)
    C {p : Chart} (hp : p.1 < 1) :
    AxisymmetricFields.partialS (integratedStream a h C d) p =
      physicalProfile a h (-CoordinateAlgebra.A h) d.axial p := by
  change fderiv ℝ (integratedStream a h C d) p (0, (1, 0)) = _
  rw [(show integratedStream a h C d =ᶠ[𝓝 p]
      physicalProfile a h (1 - CoordinateAlgebra.A h)
        (fun j => ProfileHistories.primitive (d.axial j)) by
      filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds hp)] with y hy
      exact integratedStream_eq_primitive ha hh hh1 C d hy).fderiv_eq]
  change AxisymmetricFields.partialS
    (physicalProfile a h (1 - CoordinateAlgebra.A h)
      (fun j => ProfileHistories.primitive (d.axial j))) p = _
  rw [partialS_physicalProfile ha hh hh1 (fun j => primitive_smooth (hd.axial j)) _ hp]
  simp_rw [partialX_primitive (hd.axial _)]
  rw [show 1 - CoordinateAlgebra.A h - 1 = -CoordinateAlgebra.A h by ring]

/-- The actual axial component is the direct cut sum of the axial profiles;
the derivative of the integrated stream has been computed, not postulated. -/
theorem baseVelocity_axial {a} (ha : StrictMono a) {h}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d} (hd : SmoothCoefficients d)
    C {t} (ht : t < 1) x :
    baseVelocity a h C d (t, x) 2 =
      physicalProfile a h (-CoordinateAlgebra.A h) d.axial (AxisymmetricFields.profilePoint t x) := by
  have hH := (physicalProfile_smoothAt ha hh hh1 (bundleComponent_smooth hd C 0)
    (-CoordinateAlgebra.A h) (p := AxisymmetricFields.profilePoint t x) ht).differentiableAt (by simp)
  have hK := (physicalProfile_smoothAt ha hh hh1 (bundleComponent_smooth hd C 1)
    (1 / 2 - CoordinateAlgebra.A h) (p := AxisymmetricFields.profilePoint t x) ht).differentiableAt (by simp)
  change DifferentiableAt ℝ (streamFactor a h C d) (AxisymmetricFields.profilePoint t x) at hH
  change DifferentiableAt ℝ (swirlPotential a h C d) (AxisymmetricFields.profilePoint t x) at hK
  rw [baseVelocity, AxisymmetricFields.velocity_two _ _ _ _ hH hK]
  exact ((fun {H : Chart → ℝ} {p : Chart} hH ↦ show AxisymmetricFields.partialS (fun y => y.2.1 * H y) p =
        H p + p.2.1 * AxisymmetricFields.partialS H p by
      have hs : HasFDerivAt (fun y => y.2.1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Inner)) p :=
        (hasFDerivAt_fst).comp p hasFDerivAt_snd
      unfold AxisymmetricFields.partialS
      rw [(hs.fun_mul hH.hasFDerivAt).fderiv]
      simp
      ring) hH).symm.trans (partialS_integratedStream ha hh hh1 hd C ht)

theorem partialX_swirl_primitive {f : Inner → ℝ} (hf : ContDiff ℝ ∞ f) C :
    SimilarityProfile.partialX (-C⁻¹ * ProfileHistories.primitive f ·) =
      (-C⁻¹ * f ·) := by
  funext w
  unfold SimilarityProfile.partialX
  rw [fderiv_const_mul ((primitive_smooth hf).differentiable (by simp)).differentiableAt]
  change -C⁻¹ * SimilarityProfile.partialX (ProfileHistories.primitive f) w = _
  rw [partialX_primitive hf]

theorem partialS_swirlPotential {a} (ha : StrictMono a) {h}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d} (hd : SmoothCoefficients d)
    C {p : Chart} (hp : p.1 < 1) :
    AxisymmetricFields.partialS (swirlPotential a h C d) p =
      -C⁻¹ * physicalProfile a h (-CoordinateAlgebra.A h - 1 / 2) d.phi p := by
  rw [swirlPotential, partialS_physicalProfile ha hh hh1 (bundleComponent_smooth hd C 1) _ hp]
  change physicalProfile a h (1 / 2 - CoordinateAlgebra.A h - 1)
    (fun j => SimilarityProfile.partialX (-C⁻¹ * ProfileHistories.primitive (d.phi j) ·)) p = _
  simp_rw [partialX_swirl_primitive (hd.phi _) C]
  rw [show 1 / 2 - CoordinateAlgebra.A h - 1 = -CoordinateAlgebra.A h - 1 / 2 by ring]
  unfold physicalProfile
  rw [slowSum_inner_mul ha h d.phi (fun _ => -C⁻¹) (physicalChart_positive hh hh1 hp)]
  simp [smul_eq_mul]
  ring

end CoefficientIdentification

section CartesianTails

theorem physicalUncutPrefix_smoothAt {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j)) b J
    {p} (hp : p.1 < 1) : ContDiffAt ℝ ∞ (physicalUncutPrefix h b f J) p := by
  have hc := physicalChart_smoothAt hh hh1 hp
  exact (hc.fst.rpow_const_of_ne (physicalChart_positive hh hh1 hp).ne').smul (((uncutPrefix_smoothOn hf h J).contDiffAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds (physicalChart_positive hh hh1 hp))).comp p hc)

theorem compact_jet_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → V} {U K} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hK : IsCompact K) (hKU : K ⊆ U) m :
    ∃ C, 1 ≤ C ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ m F x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (show ContinuousOn (iteratedFDeriv ℝ m F) K by
      apply ((hF.continuousOn_iteratedFDerivWithin (m := m)
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl m) hU.uniqueDiffOn).mono hKU).congr
      intro x hx
      exact (iteratedFDerivWithin_of_isOpen m hU (hKU hx)).symm)
  exact ⟨max 1 C, le_max_left _ _, fun x hx => (hC x hx).trans (le_max_right _ _)⟩

theorem compact_map_finite_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → V} (hF : ContDiff ℝ ∞ F) {K} (hK : IsCompact K) M :
    ∃ D, 1 ≤ D ∧ ∀ x ∈ K, ∀ i, 1 ≤ i → i ≤ M →
      ‖iteratedFDeriv ℝ i F x‖ ≤ D ^ i := by
  choose C hC hCb using fun i => compact_jet_bound isOpen_univ hF.contDiffOn hK
    (subset_univ K) i
  let D := 1 + ∑ i ∈ Finset.range (M + 1), C i
  have hD : 1 ≤ D := by grind [le_add_of_nonneg_right, Finset.sum_nonneg, zero_le_one]
  refine ⟨D, hD, fun x hx i hi hiM => ?_⟩
  refine (hCb i x hx).trans ((show C i ≤ D by
      have hs := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (M + 1)) =>
        zero_le_one.trans (hC j)) (Finset.mem_range.2 (Nat.lt_succ_of_le hiM))
      dsimp [D]
      linarith).trans ?_)
  simpa [pow_one] using pow_le_pow_right₀ hD hi

noncomputable def cartesianChart (h : ℝ) (z : ProblemStatement.SpaceTime) : Chart :=
  physicalChart h (AxisymmetricFields.profilePoint z.1 z.2)

noncomputable def cartesianProfile (a : ℕ → ℕ) (h b : ℝ) (f : ℕ → Inner → V)
    (z : ProblemStatement.SpaceTime) : V :=
  physicalProfile a h b f (AxisymmetricFields.profilePoint z.1 z.2)

noncomputable def cartesianUncutPrefix (h b : ℝ) (f : ℕ → Inner → V) (J : ℕ)
    (z : ProblemStatement.SpaceTime) : V :=
  physicalUncutPrefix h b f J (AxisymmetricFields.profilePoint z.1 z.2)

end CartesianTails

section NormalizedTangential

/-- Multiplication by a smooth fixed inner-coordinate factor preserves the
derived q^(2h) bound. This handles the radius factor on an active annulus. -/
theorem normalized_correction_smul_inner {a} {h} (hh : 0 < h)
    {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    {K U} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (ha : AdmissibleScales h f K a) {r : Inner → ℝ} (hr : ContDiffOn ℝ ∞ r U)
    m : ∃ C, 0 < C ∧ ∀ q, 0 < q → q ≤ 1 → ∀ w ∈ K,
      ‖blownJet m (fun y => r y.2 • (slowSum a h f y - f 0 y.2)) (q, w)‖ ≤
        C * q ^ (2 * h) := by
  let R : Chart → ℝ := fun y => r y.2
  have hR : ContDiffOn ℝ ∞ R (univ ×ˢ U) :=
    hr.comp contDiffOn_snd (fun y hy => hy.2)
  choose A hA hAb using fun i => compact_jet_bound (isOpen_univ.prod hU) hR (isCompact_singleton.prod hK : IsCompact (({1} : Set ℝ) ×ˢ K)) (fun _ hy => ⟨mem_univ _, hKU hy.2⟩ : ({1} : Set ℝ) ×ˢ K ⊆ univ ×ˢ U) i
  choose B hB hBb using fun i => normalized_correction_bound hh hf hK ha i
  let C := (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A i * B (m - i)) + 1
  have hD : 0 ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A i * B (m - i) := by
    apply Finset.sum_nonneg
    intro i hi
    have hAi := zero_le_one.trans (hA i)
    have hBi := (hB (m - i)).le
    positivity
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro q hq hq1 w hw
  let F : Chart → V := fun y => slowSum a h f y - f 0 y.2
  change ‖iteratedFDeriv ℝ m (fun y => R y • (F ∘ scaleMap q) y) (1, w)‖ ≤ _
  refine (norm_smul_jet_le_on (isOpen_Ioi.prod hU) (hR.mono (prod_mono (subset_univ _) Subset.rfl) : ContDiffOn ℝ ∞ R (Ioi 0 ×ˢ U)) (show ContDiffOn ℝ ∞ (F ∘ scaleMap q) (Ioi 0 ×ˢ U) by
      intro y hy
      apply ContDiffAt.contDiffWithinAt
      exact ((fun {y : Chart} hy ↦ ((slowSum_smoothAt ha.strictMono hf h hy).sub (((hf 0).comp contDiff_snd).contDiffAt) : ContDiffAt ℝ ∞ F y)) (mul_pos hq hy.1)).comp y (scaleMap q).contDiff.contDiffAt) (⟨by norm_num, hKU hw⟩ : ((1 : ℝ), w) ∈ Ioi 0 ×ˢ U) m).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * A i * B (m - i)) * q ^ (2 * h) := by
      apply Finset.sum_le_sum
      intro i hi
      have hC := zero_le_one.trans (hA i)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hAb i (1, w) ⟨rfl, hw⟩ : ‖iteratedFDeriv ℝ i R (1, w)‖ ≤ A i) (by positivity)) (hBb (m - i) q hq hq1 w hw : ‖iteratedFDeriv ℝ (m - i) (F ∘ scaleMap q) (1, w)‖ ≤
          B (m - i) * q ^ (2 * h))
        (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A i * B (m - i)) * q ^ (2 * h) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ C * q ^ (2 * h) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
      (rpow_nonneg hq.le _)

noncomputable def normalizedSwirl (a : ℕ → ℕ) (h C : ℝ) (d : Coefficients)
    (y : Chart) : ℝ := sqrt (2 * y.2.1) / C * slowSum a h d.phi y

noncomputable def leadingSwirl (C : ℝ) (d : Coefficients) (w : Inner) : ℝ :=
  sqrt (2 * w.1) / C * d.phi 0 w

/-- Both normalized tangential components have the claimed O(q^(2h))
correction on every fixed active annulus, in every fixed blown-up jet. -/
theorem normalized_tangential_bounds {a} {h C lo hi}
    (hh : 0 < h) (hlo : 0 < lo) {d} (hd : SmoothCoefficients d)
    (ha : AdmissibleScales h (coefficientBundle C d) (innerBox lo hi) a) m :
    ∃ B, 0 < B ∧ ∀ q, 0 < q → q ≤ 1 → ∀ w ∈ innerBox lo hi,
      ‖blownJet m (fun y => normalizedSwirl a h C d y - leadingSwirl C d y.2) (q, w)‖ ≤
        B * q ^ (2 * h) ∧
      ‖blownJet m (fun y => slowSum a h d.axial y - d.axial 0 y.2) (q, w)‖ ≤
        B * q ^ (2 * h) := by
  obtain ⟨A, hA, hAb⟩ := normalized_correction_smul_inner hh hd.phi
    (innerBox_isCompact lo hi) (isOpen_lt continuous_const continuous_fst : IsOpen {w : Inner | 0 < w.1}) (fun _ hw => hlo.trans_le hw.1.1 : innerBox lo hi ⊆ {w | 0 < w.1}) (admissible_component hd ha 6 : AdmissibleScales h d.phi (innerBox lo hi) a) (show ContDiffOn ℝ ∞ (fun w : Inner => sqrt (2 * w.1) / C) {w | 0 < w.1} by
        intro w hw
        exact (((contDiffAt_const.mul contDiffAt_fst).sqrt
          (ne_of_gt (mul_pos (by norm_num) hw))).div_const C).contDiffWithinAt) m
  obtain ⟨B, hB, hBb⟩ := normalized_correction_bound hh hd.axial (innerBox_isCompact lo hi) (admissible_component hd ha 5 : AdmissibleScales h d.axial (innerBox lo hi) a) m
  refine ⟨A + B, add_pos hA hB, fun q hq hq1 w hw => ⟨?_, ?_⟩⟩
  · have heq : (fun y => normalizedSwirl a h C d y - leadingSwirl C d y.2) =
        (fun y => (sqrt (2 * y.2.1) / C) • (slowSum a h d.phi y - d.phi 0 y.2)) := by
      funext y
      simp [normalizedSwirl, leadingSwirl, smul_eq_mul, mul_sub]
    rw [heq]
    exact (hAb q hq hq1 w hw).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB.le) (rpow_nonneg hq.le _))
  · exact (hBb q hq hq1 w hw).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hA.le) (rpow_nonneg hq.le _))

end NormalizedTangential

section PhysicalIdentification

/-- `normalizedSwirl` is the actual q^A-normalized tangential velocity:
the displayed Cartesian angular momentum is r times q^(-A) times that value.
The identity includes the axis without division by r. -/
theorem angularMoment_eq_normalizedSwirl {a} (ha : StrictMono a) {h}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d} (hd : SmoothCoefficients d)
    C {t} (ht : t < 1) x :
    -x 1 * baseVelocity a h C d (t, x) 0 + x 0 * baseVelocity a h C d (t, x) 1 =
      sqrt (2 * AxisymmetricFields.radialEnergy x) *
        (cartesianChart h (t, x)).1 ^ (-CoordinateAlgebra.A h) *
          normalizedSwirl a h C d (cartesianChart h (t, x)) := by
  rw [(fun {a : ℕ → ℕ} ha {h : ℝ}
      (hh : 0 < h) (hh1 : h < 1 / 2) {d : Coefficients} (hd : SmoothCoefficients d)
      C {t : ℝ} (ht : t < 1) x ↦ show -x 1 * baseVelocity a h C d (t, x) 0 + x 0 * baseVelocity a h C d (t, x) 1 =
        (2 * AxisymmetricFields.radialEnergy x) * C⁻¹ *
          physicalProfile a h (-CoordinateAlgebra.A h - 1 / 2) d.phi
            (AxisymmetricFields.profilePoint t x) by
      have hH : DifferentiableAt ℝ (streamFactor a h C d) (AxisymmetricFields.profilePoint t x) :=
        (physicalProfile_smoothAt ha hh hh1 (bundleComponent_smooth hd C 0)
          (-CoordinateAlgebra.A h) ht).differentiableAt (by simp)
      have hK : DifferentiableAt ℝ (swirlPotential a h C d) (AxisymmetricFields.profilePoint t x) :=
        (physicalProfile_smoothAt ha hh hh1 (bundleComponent_smooth hd C 1)
          (1 / 2 - CoordinateAlgebra.A h) ht).differentiableAt (by simp)
      rw [baseVelocity, AxisymmetricFields.velocity_zero _ _ _ _ hH hK,
        AxisymmetricFields.velocity_one _ _ _ _ hH hK,
        partialS_swirlPotential ha hh hh1 hd C ht]
      unfold AxisymmetricFields.radialEnergy
      ring) ha hh hh1 hd C ht]
  let p := AxisymmetricFields.profilePoint t x
  let q := (physicalChart h p).1
  let s := AxisymmetricFields.radialEnergy x
  let v := slowSum a h d.phi (physicalChart h p)
  have hs : 0 ≤ 2 * s := mul_nonneg (by norm_num) (AxisymmetricFields.radialEnergy_nonneg x)
  change (2 * s) * C⁻¹ * (q ^ (-CoordinateAlgebra.A h - 1 / 2) * v) =
    sqrt (2 * s) * q ^ (-CoordinateAlgebra.A h) *
      (sqrt (2 * (s / q)) / C * v)
  symm
  calc
    _ = sqrt (2 * s) ^ 2 * C⁻¹ *
        (q ^ (-CoordinateAlgebra.A h) / q ^ (1 / 2 : ℝ)) * v := by
      rw [show 2 * (s / q) = (2 * s) / q by ring, sqrt_div hs q,
        sqrt_eq_rpow q]
      ring
    _ = _ := by
      rw [(sq_sqrt hs : sqrt (2 * s) ^ 2 = 2 * s), rpow_sub (physicalChart_positive hh hh1 ht : 0 < q)]
      ring

end PhysicalIdentification

section FixedPrefixes

/-- The same cutoff plateau works for every derivative of a fixed prefix.
The estimate itself retains the derivative-dependent power loss. -/
theorem uncut_fixed_prefix_bound {a} {h} (hh : 0 < h)
    {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j)) {K}
    (ha : AdmissibleScales h f K a) J :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ m, m ≤ J + 3 →
      ∀ q, 0 < q → q < δ → ∀ w ∈ K,
        ‖iteratedFDeriv ℝ m (fun y => slowSum a h f y - uncutPrefix h f J y) (q, w)‖ ≤
          (1 / 2 : ℝ) ^ J * q ^ (h * (J + 1) - m) := by
  obtain ⟨δ, hδ, hB⟩ := (show ∃ δ, 0 < δ ∧ ∀ y, |y.1| < δ →
   cutPrefix a h f J =ᶠ[𝓝 y] uncutPrefix h f J by
      obtain ⟨δ, hδ, hb⟩ := DiagonalJetBounds.partialPotential_eventuallyEq_uncut
        (fun j => (a j : ℝ)) Prod.fst (positiveCoefficient h f) (J + 1)
      refine ⟨δ, hδ, fun y hy => ?_⟩
      filter_upwards [hb y continuous_fst.continuousAt hy] with z hz
      exact congrArg (f 0 z.2 + ·) hz)
  refine ⟨min δ 1, lt_min hδ (by norm_num), min_le_right _ _, ?_⟩
  intro m hm q hq hA w hw
  have hq1 : q ≤ 1 := (hA.trans_le (min_le_right _ _)).le
  rw [← (SolenoidalDiagonal.iteratedFDeriv_eventuallyEq ((hB (q, w) (by simpa [abs_of_pos hq] using
      (hA.trans_le (min_le_left _ _)))).mono (fun y hy => congrArg (slowSum a h f y - ·) hy) : (fun y => slowSum a h f y - cutPrefix a h f J y) =ᶠ[𝓝 (q, w)]
      (fun y => slowSum a h f y - uncutPrefix h f J y)) m).self_of_nhds]
  exact (fun {a : ℕ → ℕ} {h : ℝ} (hh : 0 < h)
      {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j))
      {K : Set Inner} (ha : AdmissibleScales h f K a)
      {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {w : Inner} (hw : w ∈ K)
      (J m : ℕ) (hm : m ≤ J + 3) ↦ show ‖iteratedFDeriv ℝ m (fun y => slowSum a h f y - cutPrefix a h f J y) (q, w)‖ ≤
        (1 / 2 : ℝ) ^ J * q ^ (h * (J + 1) - m) by
      simpa [slowSum, cutPrefix, positiveSum, SolenoidalDiagonal.potentialSum,
        slowStage, add_sub_add_left_eq_sub, Nat.cast_add, Nat.cast_one] using (DiagonalJetBounds.norm_tsum_sub_prefix_jet_le
            (slowStage_locally_zero ha.strictMono h f hq)
            (slowStage_smoothAt hf a h · hq) (h * ·) (fun i j hij =>
                mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hh.le : Monotone (fun j : ℕ => h * j))
            (m : ℝ) q hq hq1 J m (fun j hj =>
              ha.ordinary j (by omega) m (by omega) q hq hq1 w hw))) hh hf ha hq hq1 hw J m hm

/-- A fixed prefix has a growing, finite remainder order. This interface
permits one common truncation across finitely many field components and
leading powers. It still does not call a fixed tail flat to all orders. -/
theorem powered_fixed_prefix_bound {a} {h}
    (hh : 0 < h) (hh1 : h < 1 / 2)
    {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j)) lo hi b
    (ha : AdmissibleScales h f (innerBox lo hi) a) J M (hMJ : M ≤ J + 3) :
    ∃ δ C, 0 < δ ∧ 0 < C ∧ ∀ m ≤ M, ∀ p, p.1 < 1 →
      (physicalChart h p).1 < δ → (physicalChart h p).2.1 ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ m
        (fun y => physicalProfile a h b f y - physicalUncutPrefix h b f J y) p‖ ≤
          C * (physicalChart h p).1 ^ (h * (J + 1) + b - 2 * M) := by
  obtain ⟨δ, hδ, hδ1, hb⟩ := uncut_fixed_prefix_bound hh hf ha J
  apply (fun {a : ℕ → ℕ} {h : ℝ}
      (hh : 0 < h) (hh1 : h < 1 / 2)
      {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (lo hi b : ℝ)
      (ha : StrictMono a) (J M : ℕ) (P E δ : ℝ) (hE : 0 ≤ E) (hδ : 0 < δ)
      (hb : ∀ m ≤ M, ∀ q : ℝ, 0 < q → q < δ → ∀ w ∈ innerBox lo hi,
        ‖iteratedFDeriv ℝ m (fun y => slowSum a h f y - uncutPrefix h f J y) (q, w)‖ ≤
          E * q ^ (P - b + M)) ↦ show ∃ δ' C, 0 < δ' ∧ 0 < C ∧
        ∀ m ≤ M, ∀ p, p.1 < 1 → (physicalChart h p).1 < δ' →
          (physicalChart h p).2.1 ∈ Icc lo hi →
          ‖iteratedFDeriv ℝ m
            (fun y => physicalProfile a h b f y - physicalUncutPrefix h b f J y) p‖ ≤
              C * (physicalChart h p).1 ^ P by
      let S := P - b + M
      obtain ⟨D, hD, hDb⟩ : ∃ D, 1 ≤ D ∧ ∀ p, p.1 < 1 → (physicalChart h p).1 ≤ 1 →
      (physicalChart h p).2.1 ∈ Icc lo hi → ∀ i, 1 ≤ i → i ≤ M →
      ‖iteratedFDeriv ℝ i (physicalChart h) p‖ ≤ (D / (physicalChart h p).1) ^ i := by
        choose C hC hb using fun i => physicalChart_jet_bound hh hh1 lo hi i
        let D := 1 + ∑ i ∈ Finset.range (M + 1), C i
        have hD : 1 ≤ D := by grind [le_add_of_nonneg_right, Finset.sum_nonneg]
        refine ⟨D, hD, fun p hp hq1 hX i hi hin => ?_⟩
        have hq := physicalChart_positive hh hh1 hp
        calc
          _ ≤ C i * (physicalChart h p).1 ^ (-(i : ℝ)) := hb i p hp hq1 hX
          _ ≤ D ^ i * (physicalChart h p).1 ^ (-(i : ℝ)) :=
            mul_le_mul_of_nonneg_right ((show C i ≤ D by
                have hK := Finset.single_le_sum (fun j _ => (hC j).le)
                  (Finset.mem_range.2 (Nat.lt_succ_of_le hin))
                dsimp [D]
                linarith).trans (show D ≤ D ^ i by simpa only [pow_one] using pow_le_pow_right₀ hD hi)) (rpow_nonneg hq.le _)
          _ = (D / (physicalChart h p).1) ^ i := by
            rw [rpow_neg hq.le, rpow_natCast, div_pow]
            ring
      choose A hA hAb using fun i => PhysicalCoordinateBounds.physical_power_derivative_bound
        (by positivity : 0 < 2 * h) (by linarith : 2 * h < 1) b lo hi 1 i
      let K : ℕ → ℕ → ℝ := fun m i => (m.choose i : ℝ) * A i *
        ((m - i).factorial : ℝ) * E * D ^ (m - i)
      let C := (∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (m + 1), K m i) + 1
      have hI : 0 < D := lt_of_lt_of_le zero_lt_one hD
      have hKn : ∀ m i, 0 ≤ K m i := by
        intro m i
        have := hA i
        dsimp [K]
        positivity
      refine ⟨min δ 1, C, lt_min hδ (by norm_num), (show 0 < C by
          have := Finset.sum_nonneg (s := Finset.range (M + 1))
            (fun m _ => Finset.sum_nonneg (s := Finset.range (m + 1)) (fun i _ => hKn m i))
          dsimp [C]
          linarith), ?_⟩
      intro m hm p hp hB hX
      let q := (physicalChart h p).1
      have hq : 0 < q := physicalChart_positive hh hh1 hp
      have hq1 : q ≤ 1 := (hB.trans_le (min_le_right _ _)).le
      let F : Chart → V := fun y => slowSum a h f y - uncutPrefix h f J y
      have hF : ContDiffOn ℝ ∞ F {y | 0 < y.1} :=
        (slowSum_smoothOn ha hf h).sub (uncutPrefix_smoothOn hf h J)
      rw [(show (fun y => physicalProfile a h b f y - physicalUncutPrefix h b f J y) =
          (fun y => (physicalChart h y).1 ^ b • (F ∘ physicalChart h) y) by
          funext y
          simp only [physicalProfile, physicalUncutPrefix, F, comp_apply, smul_sub])]
      refine (norm_smul_jet_le_on (isOpen_lt continuous_fst continuous_const : IsOpen {y : Chart | y.1 < 1}) (show ContDiffOn ℝ ∞ (fun y => (physicalChart h y).1 ^ b) {y | y.1 < 1} by
          intro y hy
          exact (((physicalChart_smoothAt hh hh1 hy).fst).rpow_const_of_ne
            (physicalChart_positive hh hh1 hy).ne').contDiffWithinAt) (show ContDiffOn ℝ ∞ (F ∘ physicalChart h) {y | y.1 < 1} by
          intro y hy
          exact ((hF.contDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
            (physicalChart_positive hh hh1 hy))).comp y
              (physicalChart_smoothAt hh hh1 hy)).contDiffWithinAt) hp m).trans ?_
      calc
        _ ≤ ∑ i ∈ Finset.range (m + 1), K m i * q ^ (P + M - m) := by
          apply Finset.sum_le_sum
          intro i hi
          have hFi := (fun {h : ℝ} hh (hh1 : h < 1 / 2)
          {F : Chart → V} (hF : ContDiffOn ℝ ∞ F {y | 0 < y.1})
          {p : Chart} (hp : p.1 < 1) n {C D : ℝ}
          (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i F (physicalChart h p)‖ ≤ C)
          (hD : ∀ i, 1 ≤ i → i ≤ n →
            ‖iteratedFDeriv ℝ i (physicalChart h) p‖ ≤ D ^ i) ↦ show ‖iteratedFDeriv ℝ n (F ∘ physicalChart h) p‖ ≤ n.factorial * C * D ^ n by
              have ht : IsOpen {y : Chart | 0 < y.1} := isOpen_lt continuous_const continuous_fst
              have hs : IsOpen {p : Chart | p.1 < 1} := isOpen_lt continuous_fst continuous_const
              have hG : MapsTo (physicalChart h) {p | p.1 < 1} {y | 0 < y.1} :=
                fun p hp => physicalChart_positive hh hh1 hp
              simpa only [iteratedFDerivWithin_of_isOpen n hs hp] using (norm_iteratedFDerivWithin_comp_le hF (fun p hp => (physicalChart_smoothAt hh hh1 hp).contDiffWithinAt : ContDiffOn ℝ ∞ (physicalChart h) {p | p.1 < 1})
                  (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) ht.uniqueDiffOn hs.uniqueDiffOn hG hp
                  (fun i hi => by simpa only [iteratedFDerivWithin_of_isOpen i ht (hG hp)] using hC i hi)
                  (fun i hi hin => by simpa only [iteratedFDerivWithin_of_isOpen i hs hp] using hD i hi hin))) hh hh1 hF hp (m - i)
            (C := E * q ^ S) (D := D / q)
            (fun k hk => hb k (by omega) _ hq (hB.trans_le (min_le_left _ _)) _ (physicalChart_inner_mem hh hh1 hp hX))
            (fun k hk hki => hDb p hp hq1 hX k hk (by omega))
          have hAi : ‖iteratedFDeriv ℝ i (fun y => (physicalChart h y).1 ^ b) p‖ ≤
              A i * q ^ (b - i) := hAb i p hp hq1 hX
          have hJ := (hA i).le
          refine (mul_le_mul (mul_le_mul_of_nonneg_left hAi (show 0 ≤ (m.choose i : ℝ) by positivity)) hFi
            (norm_nonneg _) (by positivity)).trans_eq ?_
          dsimp only [K]
          calc
            _ = ((m.choose i : ℝ) * A i * ((m - i).factorial : ℝ) *
                E * D ^ (m - i)) *
                  (q ^ (b - i) * q ^ S / q ^ (m - i)) := by rw [div_pow]; ring
            _ = _ := by rw [(show q ^ (b - i) * q ^ S / q ^ (m - i) = q ^ (P + M - m) by
                rw [← rpow_natCast q (m - i), ← rpow_add hq, ← rpow_sub hq]
                congr 1
                rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.1 hi) : i ≤ m)]
                dsimp [S]
                ring)]
        _ = (∑ i ∈ Finset.range (m + 1), K m i) * q ^ (P + M - m) :=
          (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ i ∈ Finset.range (m + 1), K m i) * q ^ P := by
          apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun i _ => hKn m i))
          apply rpow_le_rpow_of_exponent_ge hq hq1
          have hmR : (m : ℝ) ≤ M := by exact_mod_cast hm
          linarith
        _ ≤ C * q ^ P := by
          apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hq.le _)
          have hH := Finset.single_le_sum
            (fun k (_ : k ∈ Finset.range (M + 1)) =>
              Finset.sum_nonneg (s := Finset.range (k + 1)) (fun i _ => hKn k i))
            (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
          dsimp [C]
          linarith) hh hh1 hf lo hi b ha.strictMono J M
    (h * (J + 1) + b - 2 * M) ((1 / 2 : ℝ) ^ J) δ (by positivity) hδ
  intro m hm q hq hB w hw
  refine (hb m (hm.trans hMJ) q hq hB w hw).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply rpow_le_rpow_of_exponent_ge hq (hB.le.trans hδ1)
  have hmR : (m : ℝ) ≤ M := by exact_mod_cast hm
  linarith

end FixedPrefixes

end NavierStokes.SlowBorelBase
