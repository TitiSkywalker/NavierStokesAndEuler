module

public import Euler.LpParameterIntegral
public import Euler.LpSmoothField
public import Aesop.BuiltinRules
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
public import Std.Data.DTreeMap.Internal.Balancing
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
open Real

@[expose] public section

/-!
The normalized Gaussian on ordinary three-dimensional space.  The estimates
below concern the literal Bochner integral, including its L²-to-uniform bound.
The parameterization exp(-|x|²/t) has heat generator one quarter of the Laplacian.
-/

noncomputable section

namespace EulerWholeSpaceGaussian

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerLpTranslation Filter
open scoped ContDiff ENNReal RealInnerProductSpace

def normalization (t : ℝ) : ℝ := (Real.pi*t)^(-(3:ℝ)/2)

def kernel (t : ℝ) (x : Space) : ℝ :=
  normalization t * exp (-t⁻¹*‖x‖^2)

theorem normalization_pos {t} (ht : 0 < t) : 0 < normalization t :=
  rpow_pos_of_pos (mul_pos pi_pos ht) _

theorem kernel_pos {t} (ht : 0 < t) x : 0 < kernel t x :=
  mul_pos (normalization_pos ht) (exp_pos _)

theorem kernel_nonneg {t} (ht : 0 < t) x : 0 ≤ kernel t x :=
  (kernel_pos ht x).le

theorem kernel_le_normalization {t} (ht : 0 < t) x :
    kernel t x ≤ normalization t := by
  unfold kernel
  apply mul_le_of_le_one_right (normalization_pos ht).le
  exact exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (inv_pos.2 ht).le) (sq_nonneg ‖x‖))

theorem kernel_smooth t : ContDiff ℝ ∞ (kernel t) := by
  unfold kernel
  exact contDiff_const.mul ((contDiff_const.mul (contDiff_id.norm_sq ℝ : ContDiff ℝ ∞ (fun x => ‖x‖^2))).exp)

theorem exp_integrable {b} (hb : 0 < b) :
    Integrable (fun x : Space => exp (-b*‖x‖^2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := Space) (b := (b : ℂ)) (hb) 0 0).re
  change Integrable (fun x => (Complex.exp
    (-(b : ℂ)*‖x‖^2 + 0*inner ℝ (0 : Space) x)).re) at h
  simpa [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re] using h

theorem kernel_integrable {t} (ht : 0 < t) : Integrable (kernel t) := (exp_integrable (inv_pos.2 ht)).const_mul _

theorem integral_kernel {t} (ht : 0 < t) :
    (∫ x, kernel t x) = 1 := by
  simp only [kernel]
  rw [integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (inv_pos.2 ht), (show Module.finrank ℝ Space = 3 by simp [Space])]
  simp only [Nat.cast_ofNat, div_inv_eq_mul]
  unfold normalization
  rw [← rpow_add (mul_pos pi_pos ht)]
  norm_num

theorem kernel_sq_integrable {t} (ht : 0 < t) :
    Integrable (fun x => kernel t x ^ 2) := by
  apply ((kernel_integrable ht).const_mul (normalization t)).mono'
    ((kernel_smooth t).continuous.pow 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖kernel t x ^ 2‖ ≤ normalization t * kernel t x
  rw [norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right (kernel_le_normalization ht x) (kernel_nonneg ht x)

theorem kernel_memLp {t} (ht : 0 < t) : MemLp (kernel t) 2 volume :=
  (memLp_two_iff_integrable_sq (kernel_smooth t).continuous.aestronglyMeasurable).2
    (kernel_sq_integrable ht)

theorem integral_kernel_sq_le {t} (ht : 0 < t) :
    (∫ x, kernel t x ^ 2) ≤ normalization t := by
  calc
    _ ≤ ∫ x, normalization t * kernel t x :=
      integral_mono (kernel_sq_integrable ht) ((kernel_integrable ht).const_mul _)
        (fun x => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (kernel_le_normalization ht x) (kernel_nonneg ht x))
    _ = normalization t := by rw [integral_const_mul, integral_kernel ht, mul_one]

theorem sqrt_normalization {t} (ht : 0 < t) :
    sqrt (normalization t) = (Real.pi*t)^(-(3:ℝ)/4) := by
  rw [sqrt_eq_rpow, normalization, ← rpow_mul (mul_pos pi_pos ht).le]
  norm_num

theorem sqrt_normalization_le {t} (ht : 0 < t) :
    sqrt (normalization t) ≤ t^(-(3:ℝ)/4) := by
  rw [sqrt_normalization ht]
  apply rpow_le_rpow_of_nonpos ht
  · nlinarith [pi_pos, two_le_pi]
  · norm_num

section Averaging

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual whole-space Gaussian average, with no periodic identification. -/
def average (t : ℝ) (f : Space → V) (x : Space) : V :=
  ∫ y, kernel t y • f (x+y)

theorem average_integrable_of_bound {t} (ht : 0 < t)
    (f : Space → V) (hf : Continuous f) C (hb : ∀ x, ‖f x‖ ≤ C) x :
    Integrable (fun y => kernel t y • f (x+y)) := by
  apply ((kernel_integrable ht).mul_const C).mono'
    (((kernel_smooth t).continuous.smul (hf.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
  apply Eventually.of_forall
  intro y
  change ‖kernel t y • f (x+y)‖ ≤ kernel t y * C
  rw [norm_smul, norm_of_nonneg (kernel_nonneg ht y)]
  exact mul_le_mul_of_nonneg_left (hb _) (kernel_nonneg ht y)

/-- Cauchy--Schwarz for scalar multiplication, in a form that retains the
ordinary L² norm of a Banach-valued field. -/
theorem norm_integral_smul_le (k : Space → ℝ) (f : Space → V)
    (hk : MemLp k 2 volume) (hf : MemLp f 2 volume) :
    ‖∫ x, k x • f x‖ ≤
      sqrt (∫ x, ‖k x‖^2) * (eLpNorm f 2 volume).toReal := by
  have hA : (∫ x, ‖k x‖*‖f x‖) ≤
      sqrt (∫ x, ‖k x‖^2) * sqrt (∫ x, ‖f x‖^2) := by
    simpa [rpow_two, sqrt_eq_rpow] using (integral_mul_le_Lp_mul_Lq_of_nonneg (show (2:ℝ).HolderConjugate 2 by norm_num [holderConjugate_iff])
        (Eventually.of_forall (fun x => norm_nonneg (k x)))
        (Eventually.of_forall (fun x => norm_nonneg (f x))) (show MemLp (‖k ·‖) (ENNReal.ofReal (2:ℝ)) volume by simpa using hk.norm) (show MemLp (‖f ·‖) (ENNReal.ofReal (2:ℝ)) volume by simpa using hf.norm))
  rw [(show sqrt (∫ x, ‖f x‖^2) = (eLpNorm f 2 volume).toReal by
      rw [EulerLpParameterIntegral.integral_norm_sq_eq volume f hf,
        sqrt_sq ENNReal.toReal_nonneg])] at hA
  exact (norm_integral_le_integral_norm _).trans (by simpa [norm_smul] using hA)

/-- The three-dimensional smoothing power t^(-3/4) is proved from the
normalized Gaussian density and the ordinary whole-space L² norm. -/
theorem average_norm_le_L2 {t} (ht : 0 < t) (f : Space → V)
    (hf : MemLp f 2 volume) x :
    ‖average t f x‖ ≤ t^(-(3:ℝ)/4) * (eLpNorm f 2 volume).toReal := by
  have hmp := measurePreserving_add_left (volume : Measure Space) x
  have he : eLpNorm (fun y => f (x+y)) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp
  have h := norm_integral_smul_le (kernel t) (fun y => f (x+y)) (kernel_memLp ht) (hf.comp_measurePreserving hmp : MemLp (fun y => f (x+y)) 2 volume)
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((sqrt_le_sqrt (show (∫ y, ‖kernel t y‖^2) ≤ normalization t by simpa [norm_eq_abs, sq_abs] using integral_kernel_sq_le ht)).trans (sqrt_normalization_le ht)) ENNReal.toReal_nonneg)

theorem average_smoothField_norm {t} (ht : 0 < t) (A : SmoothL2Field V) x :
    ‖average t A.field x‖ ≤ t^(-(3:ℝ)/4) * ‖A.toLp‖ := by grind [SmoothL2Field.toLp, Lp.norm_toLp, average_norm_le_L2]

end Averaging
end EulerWholeSpaceGaussian
