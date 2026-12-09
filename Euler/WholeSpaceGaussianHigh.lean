module

public import Euler.WholeSpaceGaussianFields
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! The small-time heat remainder from genuine third spatial L² derivatives. -/

noncomputable section

namespace EulerWholeSpaceGaussian

open MeasureTheory InnerProductSpace EulerSmoothLimit Filter Set ContinuousLinearMap
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSobolevBoundedField
  EulerOrdinarySobolev EulerVectorCalculus
open scoped ContDiff ENNReal RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The heat remainder of one actual spatial derivative is O(ε^(1/4))
times the third spatial L² tensor. No Hölder or heat estimate is assumed. -/
theorem derivative_high_remainder (A : SmoothL2Field V) j x
    {ε} (hε : 0 < ε) :
    ‖fderiv ℝ A.field x (axis j) -
        average ε (A.directionalField (axis j)).field x‖ ≤
      3*ε^((1:ℝ)/4)*‖A.jetLp 3‖ := by
  let D := A.directionalField (axis j)
  let F : ℝ → V := fun t => scaledAverage t D.field x
  let B : ℝ → ℝ := fun t => (3/4:ℝ)*t^(-(3:ℝ)/4)*‖A.jetLp 3‖
  have hd (t : ℝ) (ht : t ∈ Ioo 0 ε) :
      HasDerivAt F ((1/4:ℝ) • secondAverage t D.field x) t :=
    scaledAverage_field_hasDerivAt ht.1 D x
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le hε.le (scaledAverage_continuous D.field D.smooth.continuous
      ‖finiteField D‖ (field_sup_bound D) x : Continuous F).continuousOn
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall (fun t ht ↦ show ‖deriv F t‖ ≤ B t by
        rw [(hd t ht).deriv, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
        exact (mul_le_mul_of_nonneg_left (secondAverage_directional_bound ht.1 A j x)
            (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq (by dsimp [B]; ring))) (((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(3:ℝ)/4)).const_mul
        (3/4:ℝ)).mul_const ‖A.jetLp 3‖ : IntervalIntegrable B volume 0 ε)
  rw [(show (∫ t in (0:ℝ)..ε, B t) = 3*ε^((1:ℝ)/4)*‖A.jetLp 3‖ by
      dsimp [B]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(3:ℝ)/4))]
      rw [show -(3:ℝ)/4+1=(1:ℝ)/4 by norm_num,
        Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0)]
      ring)] at h
  change ‖scaledAverage ε D.field x-scaledAverage 0 D.field x‖ ≤ _ at h
  rw [scaledAverage_eq hε, scaledAverage_zero, norm_sub_rev] at h
  exact h

end EulerWholeSpaceGaussian
