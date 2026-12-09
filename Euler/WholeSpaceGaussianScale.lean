module

public import Euler.WholeSpaceGaussianKernel
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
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
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
open Real

@[expose] public section

/-! The same Gaussian average as a continuous dilation of a fixed kernel. -/

noncomputable section

namespace EulerWholeSpaceGaussian

open MeasureTheory InnerProductSpace EulerSmoothLimit Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

theorem normalization_sq {c} (hc : 0 < c) :
    normalization (c^2) = (c^3)⁻¹*normalization 1 := by
  unfold normalization
  rw [mul_one, mul_rpow pi_pos.le (sq_nonneg c)]
  rw [(show (c^2)^(-(3:ℝ)/2) = (c^3)⁻¹ by
      rw [← rpow_natCast, ← rpow_mul hc.le]
      norm_num [rpow_neg, rpow_natCast]), mul_comm]

section Averaging

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- This formula continues the actual heat average to t=0 by dilation. -/
def scaledAverage (t : ℝ) (f : Space → V) (x : Space) : V :=
  ∫ y, kernel 1 y • f (x+sqrt t • y)

theorem scaledAverage_eq {t} (ht : 0 < t) (f : Space → V) x :
    scaledAverage t f x = average t f x := by
  have hc : 0 < sqrt t := sqrt_pos.2 ht
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure Space)
    (fun y => kernel t y • f (x+y)) (sqrt t) (hR := hc.le)
  simp [(fun y ↦ show kernel t (sqrt t • y) =
      (sqrt t ^ 3)⁻¹*kernel 1 y by
      simpa [sq_sqrt ht.le] using (fun {c : ℝ} hc y ↦ show kernel (c^2) (c • y) = (c^3)⁻¹*kernel 1 y by
          unfold kernel
          rw [normalization_sq hc, norm_smul, norm_of_nonneg hc.le, mul_pow]
          rw [(show -(c^2)⁻¹*(c^2*‖y‖^2) = -(1:ℝ)⁻¹*‖y‖^2 by field_simp)]
          ring) hc y), mul_smul, integral_smul, (show Module.finrank ℝ Space = 3 by simp)] at h
  change (sqrt t ^ 3)⁻¹ • scaledAverage t f x =
    (sqrt t ^ 3)⁻¹ • average t f x at h
  exact (smul_right_injective V (inv_ne_zero (pow_ne_zero 3 hc.ne'))).eq_iff.1 h

theorem scaledAverage_zero [CompleteSpace V] (f : Space → V) x : scaledAverage 0 f x = f x := by simp [scaledAverage, sqrt_zero, zero_smul, add_zero, integral_smul_const, one_smul, integral_kernel]

theorem scaledAverage_continuous (f : Space → V) (hf : Continuous f)
    C (hb : ∀ x, ‖f x‖ ≤ C) x :
    Continuous (fun t => scaledAverage t f x) := by
  apply continuous_of_dominated (bound := fun y => kernel 1 y*C)
  · intro t
    exact ((kernel_smooth 1).continuous.smul
      (hf.comp (show Continuous (fun y => x+sqrt t • y) by fun_prop))).aestronglyMeasurable
  · intro t
    exact Eventually.of_forall (fun y => by
      rw [norm_smul, norm_of_nonneg (kernel_nonneg (by norm_num) y)]
      exact mul_le_mul_of_nonneg_left (hb _) (kernel_nonneg (by norm_num) y))
  · exact (kernel_integrable (by norm_num : (0:ℝ)<1)).mul_const C
  · exact Eventually.of_forall (fun y =>
      continuous_const.smul (hf.comp
        (show Continuous (fun t => x+sqrt t • y) by fun_prop)))

end Averaging
end EulerWholeSpaceGaussian
