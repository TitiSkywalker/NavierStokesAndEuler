module

public import NavierStokes.R3.ComparisonSetup
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Tactic.FunProp.Elab
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

/-!
# Smooth spatial cutoffs for whole-space comparison

The fixed bump is one on the unit ball and supported in the ball of radius two.
All scaled cutoffs are obtained from this same bump by dilation.  In particular,
the constants in their derivative estimates do not depend on the radius.
-/


noncomputable section

open Set Filter Metric
open scoped ContDiff Topology BigOperators

namespace NavierStokesR3.ComparisonCutoffs
open scoped ContDiff Topology BigOperators

open ProblemStatement
open NavierStokes.ProblemStatement (coordinateVector)

/-- The fixed bump with inner radius one and outer radius two. -/
noncomputable def baseBump : ContDiffBump (0 : Space) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- The unscaled cutoff. -/
def baseCutoff (x : Space) : ℝ := baseBump x

/-- The cutoff at spatial radius `R`; its estimates are stated for `0 < R`. -/
def cutoff (R : ℝ) (x : Space) : ℝ := baseCutoff (R⁻¹ • x)

/-- The weight in the localized energy. -/
def weight (R : ℝ) (x : Space) : ℝ := cutoff R x ^ 8

/-- The multiplier used to commute the pressure operator. -/
def multiplier (R : ℝ) (x : Space) : ℝ := cutoff R x ^ 2

theorem baseCutoff_smooth : ContDiff ℝ ∞ baseCutoff := baseBump.contDiff

theorem baseCutoff_nonneg x : 0 ≤ baseCutoff x := baseBump.nonneg

theorem baseCutoff_le_one x : baseCutoff x ≤ 1 := baseBump.le_one

theorem baseCutoff_hasCompactSupport : HasCompactSupport baseCutoff :=
  baseBump.hasCompactSupport

theorem cutoff_smooth R : ContDiff ℝ ∞ (cutoff R) :=
  baseCutoff_smooth.comp (by fun_prop)

theorem cutoff_nonneg R x : 0 ≤ cutoff R x :=
  baseCutoff_nonneg _

theorem cutoff_le_one R x : cutoff R x ≤ 1 :=
  baseCutoff_le_one _

theorem cutoff_mem_Icc R x : cutoff R x ∈ Icc (0 : ℝ) 1 :=
  ⟨cutoff_nonneg R x, cutoff_le_one R x⟩

theorem norm_scaled {R} (hR : 0 < R) (x : Space) :
    ‖R⁻¹ • x‖ = ‖x‖ / R := by
  simp [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, div_eq_inv_mul]

attribute [local simp] dist_zero_right

theorem cutoff_eq_one {R} (hR : 0 < R) {x} (hx : ‖x‖ ≤ R) :
    cutoff R x = 1 := by
  apply (fun {x : Space} hx ↦ show baseCutoff x = 1 by
      apply baseBump.one_of_mem_closedBall
      simpa [baseBump, mem_closedBall] using hx)
  rw [norm_scaled hR, div_le_one hR]
  exact hx

theorem cutoff_eq_zero {R} (hR : 0 < R) {x} (hx : 2 * R ≤ ‖x‖) :
    cutoff R x = 0 := by
  apply (fun {x : Space} hx ↦ show baseCutoff x = 0 by
      apply baseBump.zero_of_le_dist
      simpa [baseBump] using hx)
  rw [norm_scaled hR, le_div_iff₀ hR]
  exact hx

theorem cutoff_support_subset {R} (hR : 0 < R) :
    Function.support (cutoff R) ⊆ ball (0 : Space) (2 * R) := by
  intro x hx
  by_contra h
  apply hx
  exact cutoff_eq_zero hR (by simpa [mem_ball, not_lt] using h)

theorem cutoff_tsupport_subset {R} (hR : 0 < R) :
    tsupport (cutoff R) ⊆ closedBall (0 : Space) (2 * R) :=
  closure_minimal ((cutoff_support_subset hR).trans ball_subset_closedBall) isClosed_closedBall

theorem cutoff_hasCompactSupport {R} (hR : 0 < R) :
    HasCompactSupport (cutoff R) :=
  (isCompact_closedBall (0 : Space) (2 * R)).of_isClosed_subset
    isClosed_closure (cutoff_tsupport_subset hR)

theorem weight_smooth R : ContDiff ℝ ∞ (weight R) :=
  (cutoff_smooth R).pow 8

theorem weight_nonneg R x : 0 ≤ weight R x :=
  pow_nonneg (cutoff_nonneg R x) 8

theorem weight_le_one R x : weight R x ≤ 1 := pow_le_one₀ (cutoff_nonneg R x) (cutoff_le_one R x)

theorem weight_hasCompactSupport {R} (hR : 0 < R) :
    HasCompactSupport (weight R) := by
  change HasCompactSupport ((fun a => a ^ 8) ∘ cutoff R)
  exact (cutoff_hasCompactSupport hR).comp_left (by norm_num)

theorem weight_eq_one {R} (hR : 0 < R) {x} (hx : ‖x‖ ≤ R) :
    weight R x = 1 := by simp [weight, cutoff_eq_one hR hx]

theorem exists_derivative_bound n :
    ∃ C, 0 < C ∧ ∀ x, ‖iteratedFDeriv ℝ n baseCutoff x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (baseCutoff_hasCompactSupport.iteratedFDeriv n).exists_bound_of_continuous
    (ContDiff.continuous_iteratedFDeriv le_rfl (contDiff_infty.1 baseCutoff_smooth n))
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x => (hC x).trans (le_max_right _ _)⟩

/-- A fixed positive bound for the `n`th derivative of the unscaled bump. -/
def derivativeConstant (n : ℕ) : ℝ := Classical.choose (exists_derivative_bound n)

theorem derivativeConstant_pos n : 0 < derivativeConstant n :=
  (Classical.choose_spec (exists_derivative_bound n)).1

def dilation (R : ℝ) : Space →L[ℝ] Space :=
  R⁻¹ • ContinuousLinearMap.id ℝ Space

theorem norm_dilation_le {R} (hR : 0 < R) : ‖dilation R‖ ≤ R⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hR.le)
  intro x
  change ‖R⁻¹ • x‖ ≤ R⁻¹ * ‖x‖
  rw [norm_scaled hR, div_eq_inv_mul]

/-- Each spatial derivative contributes precisely one inverse power of the radius. -/
theorem cutoff_iteratedFDeriv_le {R} (hR : 0 < R) n x :
    ‖iteratedFDeriv ℝ n (cutoff R) x‖ ≤ derivativeConstant n / R ^ n := by
  change ‖iteratedFDeriv ℝ n (baseCutoff ∘ dilation R) x‖ ≤ _
  rw [(dilation R).iteratedFDeriv_comp_right (contDiff_infty.1 baseCutoff_smooth n) x le_rfl]
  calc
    ‖(iteratedFDeriv ℝ n baseCutoff (dilation R x)).compContinuousLinearMap
        (fun _ => dilation R)‖
        ≤ ‖iteratedFDeriv ℝ n baseCutoff (dilation R x)‖ *
          ∏ _, ‖dilation R‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ n baseCutoff (dilation R x)‖ * (R⁻¹) ^ n := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        ∏ _, ‖dilation R‖ ≤ ∏ _, R⁻¹ :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => norm_dilation_le hR)
        _ = (R⁻¹) ^ n := by simp
    _ ≤ derivativeConstant n * (R⁻¹) ^ n :=
      mul_le_mul_of_nonneg_right ((fun x ↦ ((Classical.choose_spec (exists_derivative_bound n)).2 x : ‖iteratedFDeriv ℝ n baseCutoff x‖ ≤ derivativeConstant n)) _) (by positivity)
    _ = derivativeConstant n / R ^ n := by simp [div_eq_mul_inv]

theorem cutoff_fderiv_le {R} (hR : 0 < R) x :
    ‖fderiv ℝ (cutoff R) x‖ ≤ derivativeConstant 1 / R := by
  have hn := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := cutoff R) (x := x) (n := 0)
  simp only [norm_iteratedFDeriv_zero] at hn
  rw [hn]
  simpa only [pow_one] using cutoff_iteratedFDeriv_le hR 1 x

theorem cutoff_second_fderiv_le {R} (hR : 0 < R) x :
    ‖fderiv ℝ (fderiv ℝ (cutoff R)) x‖ ≤ derivativeConstant 2 / R ^ 2 := by
  have hn := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fderiv ℝ (cutoff R))
    (x := x) (n := 0)
  simp only [norm_iteratedFDeriv_zero] at hn
  rw [hn, norm_iteratedFDeriv_fderiv]
  exact cutoff_iteratedFDeriv_le hR 2 x

/-- The scalar spatial Laplacian, using the fixed standard coordinate vectors. -/
def laplacian (f : Space → ℝ) (x : Space) : ℝ :=
  ∑ i, NavierStokes.PeriodicIntegration.spatialPartial i
    (NavierStokes.PeriodicIntegration.spatialPartial i f) x

theorem norm_partial_partial_le {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    i j (x : Space) :
    ‖NavierStokes.PeriodicIntegration.spatialPartial i
      (NavierStokes.PeriodicIntegration.spatialPartial j f) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  change ‖fderiv ℝ (fderiv ℝ f · (coordinateVector j)) x (coordinateVector i)‖ ≤ _
  rw [(fun {f : Space → ℝ} hf
      (x a b : Space) ↦ show fderiv ℝ (fderiv ℝ f · b) x a =
        fderiv ℝ (fderiv ℝ f) x a b by
      simpa using congrArg (fun A => A a)
        (fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x : DifferentiableAt ℝ (fderiv ℝ f) x) (differentiableAt_const b))) hf]
  have hv (k : Fin 3) : ‖coordinateVector k‖ ≤ 1 := by
    simp [coordinateVector]
  exact ((fderiv ℝ (fderiv ℝ f) x (coordinateVector i)).unit_le_opNorm
    (coordinateVector j) (hv j)).trans
    ((fderiv ℝ (fderiv ℝ f) x).unit_le_opNorm (coordinateVector i) (hv i))

theorem eventually_cutoff_eq_one x :
    ∀ᶠ R in atTop, cutoff R x = 1 := by
  filter_upwards [(fun {K : Set Space} hK ↦ show ∀ᶠ R in atTop, EqOn (cutoff R) (fun _ => 1) K by
      obtain ⟨R₀, _, h⟩ : ∃ R₀ > 0, ∀ R ≥ R₀, EqOn (cutoff R) (fun _ => 1) K := by
        obtain ⟨R₀, hR₀, hA⟩ := hK.isBounded.exists_pos_norm_le
        exact ⟨R₀, hR₀, fun R hR x hx => cutoff_eq_one (hR₀.trans_le hR)
          ((hA x hx).trans hR)⟩
      exact eventually_atTop.2 ⟨R₀, h⟩) (isCompact_singleton (x := x))] with R hR
  exact hR (mem_singleton x)

theorem cutoff_tendsto_one x :
    Tendsto (fun R => cutoff R x) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_cutoff_eq_one x] with R hR
  exact hR.symm

end NavierStokesR3.ComparisonCutoffs
