module

public import Euler.MeanBoundaryDifference
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
open ENNReal

@[expose] public section

/-! Uniform bounds for actual cutoff difference quotients from classical derivative bounds. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanCutoffCurl
open scoped ContDiff ENNReal

/-- A support-volume bound, derived from the genuine Lp seminorm. -/
theorem lpNorm_le_bound_volume {E} [NormedAddCommGroup E]
    (f : Space → E) (hf : AEStronglyMeasurable f volume) K
    (hK : volume K ≠ (∞ : ℝ≥0∞)) C (hC : 0 ≤ C)
    (hbound : ∀ x, ‖f x‖ ≤ C) (hzero : ∀ x ∉ K, f x = 0) p :
    lpNorm f p volume ≤ C * (volume K).toReal ^ (1 / p.toReal) := by
  simpa [toReal_eLpNorm hf, toReal_mul, toReal_ofReal hC,
    toReal_rpow] using (toReal_mono (show ENNReal.ofReal C * volume K ^ (1 / p.toReal) ≠ (∞ : ℝ≥0∞) by
        exact mul_ne_top ofReal_ne_top
          (rpow_ne_top_of_nonneg (by positivity) hK)) (show eLpNorm f p volume ≤ ENNReal.ofReal C * volume K ^ (1 / p.toReal) by
        calc
          _ ≤ eLpNorm (K.indicator (fun _ => C)) p volume := by
            apply eLpNorm_mono
            intro x
            by_cases hx : x ∈ K
            · simpa [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg hC] using hbound x
            · aesop
          _ ≤ _ := by
            simpa [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hC] using
              (eLpNorm_indicator_const_le (μ := (volume : Measure Space)) (s := K) C p)))

theorem differenceQuotient_fderiv (χ : Cutoff) a h x :
    fderiv ℝ (χ.differenceQuotient a h).field x =
      h⁻¹ • (fderiv ℝ χ.field (x+h•a) - fderiv ℝ χ.field x) := by
  change fderiv ℝ (h⁻¹ • ((χ.translate (h•a)).field - χ.field)) x = _
  rw [fderiv_const_smul (f := (χ.translate (h•a)).field - χ.field)
      (((χ.translate (h•a)).smooth.sub χ.smooth).differentiable (by simp) x) h⁻¹,
    fderiv_sub (f := (χ.translate (h•a)).field) (g := χ.field)
      ((χ.translate (h•a)).smooth.differentiable (by simp) x)
      (χ.smooth.differentiable (by simp) x)]
  change h⁻¹ • (fderiv ℝ (fun y => χ.field (y+h•a)) x - fderiv ℝ χ.field x) = _
  rw [fderiv_comp_add_right]

theorem differenceQuotient_support (χ : Cutoff) R
    (hsupport : tsupport χ.field ⊆ Metric.closedBall (0 : Space) R)
    a h (hstep : ‖h • a‖ ≤ 1) :
    tsupport (χ.differenceQuotient a h).field ⊆ Metric.closedBall (0 : Space) (R+1) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hn
  have hB : R+1 < ‖x‖ := by aesop
  exact hx (show (χ.differenceQuotient a h).field x = 0 by
      rw [Cutoff.differenceQuotient_field, image_eq_zero_of_notMem_tsupport (show x ∉ tsupport χ.field by
          intro ht
          have ht' := hsupport ht
          simp [Metric.mem_closedBall, dist_zero_right] at ht'
          linarith),
        image_eq_zero_of_notMem_tsupport (show x+h•a ∉ tsupport χ.field by
            intro ht
            have ht' := hsupport ht
            simp [Metric.mem_closedBall, dist_zero_right] at ht'
            have hA := norm_sub_le (x+h•a) (h•a)
            rw [add_sub_cancel_right] at hA
            linarith), sub_self, mul_zero])

def cutoffDifferenceConstant (R M₁ M₂ : ℝ) : ℝ :=
  3 * cutoffCurlConstant *
    (M₁ + M₂ * (volume (Metric.closedBall (0 : Space) (R+1))).toReal ^ (1/3 : ℝ))

end EulerMeanBoundary
