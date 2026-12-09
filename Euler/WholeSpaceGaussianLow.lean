module

public import Euler.WholeSpaceGaussianIntegration
public import Aesop.BuiltinRules
public import Batteries.Logic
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
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Real

@[expose] public section

/-! The low-frequency derivative of the true Gaussian average is controlled
by the ordinary L² norm of the original field. -/

noncomputable section

namespace EulerWholeSpaceGaussian

open MeasureTheory InnerProductSpace EulerSmoothLimit Filter
open scoped ContDiff ENNReal RealInnerProductSpace

theorem firstKernel_sq_bound {t} (ht : 0 < t) a y :
    ‖firstKernel t a y‖^2 ≤
      (8*t⁻¹*normalization t*‖a‖^2)*wideKernel t y := by
  calc
    _ = 4*t⁻¹^2*‖⟪y,a⟫_ℝ‖^2*(kernel t y)^2 := by
      simp only [firstKernel, norm_mul, norm_neg, norm_ofNat,
        norm_of_nonneg (inv_pos.2 ht).le, norm_of_nonneg (kernel_nonneg ht y)]
      ring
    _ ≤ 4*t⁻¹^2*(‖y‖^2*‖a‖^2)*(normalization t*kernel t y) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (show ‖⟪y,a⟫_ℝ‖^2 ≤ ‖y‖^2*‖a‖^2 by
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg ⟪y,a⟫_ℝ) (norm_inner_le_norm y a : ‖⟪y,a⟫_ℝ‖ ≤ ‖y‖*‖a‖) 2) (by positivity)
      · grind [pow_two, mul_le_mul_of_nonneg_right, kernel_le_normalization, kernel_nonneg]
      · positivity
      · positivity
    _ = (4*t⁻¹^2*normalization t*‖a‖^2)*(‖y‖^2*kernel t y) := by ring
    _ ≤ (4*t⁻¹^2*normalization t*‖a‖^2)*(2*t*wideKernel t y) :=
      mul_le_mul_of_nonneg_left (norm_sq_kernel_le ht y)
        (by have := (normalization_pos ht).le; positivity)
    _ = _ := by field_simp; ring

theorem firstKernel_memLp {t} (ht : 0 < t) a :
    MemLp (firstKernel t a) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (firstKernel_smooth t a).continuous.aestronglyMeasurable).2
  apply ((wideKernel_integrable ht).const_mul
    (8*t⁻¹*normalization t*‖a‖^2)).mono'
    (((firstKernel_smooth t a).continuous.norm).pow 2).aestronglyMeasurable
  exact Eventually.of_forall (fun y => by
    change ‖‖firstKernel t a y‖^2‖ ≤ _
    rw [norm_of_nonneg (sq_nonneg _)]
    exact firstKernel_sq_bound ht a y)

def lowCost : ℝ := sqrt (8*normalization 1*(2:ℝ)^((3:ℝ)/2))

theorem lowCost_nonneg : 0 ≤ lowCost := sqrt_nonneg _

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem average_first_L2_bound (f : Space → V) (hf : ContDiff ℝ ∞ f)
    (hLp : MemLp f 2 volume) C₀ C₁
    (h₀ : ∀ x, ‖f x‖ ≤ C₀) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁) a x :
    ‖average 1 (fderiv ℝ f · a) x‖ ≤
      lowCost*‖a‖*(eLpNorm f 2 volume).toReal := by
  rw [average_first_identity (by norm_num : (0:ℝ)<1) f hf C₀ C₁ h₀ h₁ a x, norm_neg]
  have hmp := measurePreserving_add_left (volume : Measure Space) x
  have he : eLpNorm (fun y => f (x+y)) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_comp_measurePreserving hLp.aestronglyMeasurable hmp
  have h := norm_integral_smul_le (firstKernel 1 a) (fun y => f (x+y))
    (firstKernel_memLp (by norm_num : (0:ℝ)<1) a) (hLp.comp_measurePreserving hmp : MemLp (fun y => f (x+y)) 2 volume)
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((show sqrt (∫ y, ‖firstKernel 1 a y‖^2) ≤ lowCost*‖a‖ by
      simpa [inv_one, mul_one, sqrt_mul (by
        have := normalization_pos (by norm_num : (0:ℝ)<1)
        positivity : 0 ≤ 8*normalization 1*(2:ℝ)^((3:ℝ)/2)),
        sqrt_sq (norm_nonneg a), lowCost] using (sqrt_le_sqrt ((fun {t : ℝ} ht ↦ show (∫ y, ‖firstKernel t a y‖^2) ≤
            (8*normalization t*(2:ℝ)^((3:ℝ)/2))*t⁻¹*‖a‖^2 by
               calc
                 _ ≤ ∫ y, (8*t⁻¹*normalization t*‖a‖^2)*wideKernel t y :=
                   integral_mono ((memLp_two_iff_integrable_sq_norm
                     (firstKernel_smooth t a).continuous.aestronglyMeasurable).1 (firstKernel_memLp ht a))
                     ((wideKernel_integrable ht).const_mul _) (firstKernel_sq_bound ht a)
                 _ = _ := by rw [integral_const_mul, integral_wideKernel ht]; ring) (by norm_num : (0:ℝ)<1))))) ENNReal.toReal_nonneg)

end EulerWholeSpaceGaussian
