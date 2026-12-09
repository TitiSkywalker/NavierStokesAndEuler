module

public import Euler.WholeSpaceGaussianHigh
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Euler.MeanVectorIdentities

@[expose] public section

/-! The logarithmic middle heat scales for an actual elliptic curl equation. -/

noncomputable section

namespace EulerWholeSpaceGaussian

open MeasureTheory InnerProductSpace EulerSmoothLimit Filter Set ContinuousLinearMap
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSobolevBoundedField
  EulerOrdinarySobolev EulerVectorCalculus EulerMeanHarmonic EulerMeanVectorIdentities Laplacian
open scoped ContDiff ENNReal RealInnerProductSpace Topology

def middleCost : ℝ := 5*(2:ℝ)^((3:ℝ)/2)

theorem middleCost_nonneg : 0 ≤ middleCost := by unfold middleCost; positivity

theorem secondAverage_elliptic (A G H : SmoothL2Field ℝ) a b j
    (hΔ : ∀ y, Δ A.field y = partialDerivative G.field a y-partialDerivative H.field b y)
    {t} (ht : 0 < t) x :
    secondAverage t (A.directionalField (axis j)).field x =
      average t ((G.directionalField (axis a)).directionalField (axis j)).field x -
        average t ((H.directionalField (axis b)).directionalField (axis j)).field x := by
  rw [secondAverage_eq_laplacian ht]
  rw [(show Δ (A.directionalField (axis j)).field =
      fun y => ((G.directionalField (axis a)).directionalField (axis j)).field y -
        ((H.directionalField (axis b)).directionalField (axis j)).field y by
      funext y
      change Δ (partialDerivative A.field j) y = _
      rw [laplacian_partialDerivative A.field A.smooth j y, funext hΔ,
        partialDerivative_sub _ _ (contDiff_partialDerivative G.field G.smooth a)
          (contDiff_partialDerivative H.field H.smooth b)]
      rfl), average_sub ht _ _ ((G.directionalField (axis a)).directionalField (axis j)).memLp
    ((H.directionalField (axis b)).directionalField (axis j)).memLp]

/-- Integrating the genuine 1/t estimate gives the logarithmic middle term. -/
theorem derivative_elliptic_middle (A G H : SmoothL2Field ℝ) a b j
    (hΔ : ∀ y, Δ A.field y = partialDerivative G.field a y-partialDerivative H.field b y)
    W (hG : ∀ y, ‖G.field y‖ ≤ W) (hH : ∀ y, ‖H.field y‖ ≤ W)
    x {ε} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖average ε (A.directionalField (axis j)).field x -
        average 1 (A.directionalField (axis j)).field x‖ ≤
      middleCost*W*(-Real.log ε) := by
  let D := A.directionalField (axis j)
  let F : ℝ → ℝ := fun t => scaledAverage t D.field x
  let B : ℝ → ℝ := fun t => middleCost*t⁻¹*W
  have hd (t : ℝ) (ht : t ∈ Ioo ε 1) :
      HasDerivAt F ((1/4:ℝ) • secondAverage t D.field x) t :=
    scaledAverage_field_hasDerivAt (hε.trans ht.1) D x
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le hε1 (scaledAverage_continuous D.field D.smooth.continuous
      ‖finiteField D‖ (field_sup_bound D) x : Continuous F).continuousOn
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall (fun t ht ↦ show ‖deriv F t‖ ≤ B t by
         rw [(hd t ht).deriv]
         exact (fun {t : ℝ} ht ↦ show ‖(1/4:ℝ) • secondAverage t (A.directionalField (axis j)).field x‖ ≤
        middleCost*t⁻¹*W by
             have hg := average_field_second_bound ht G W hG (axis j) (axis a) x
             have hh := average_field_second_bound ht H W hH (axis j) (axis b) x
             simp [axis_norm, mul_one] at hg hh
             rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),
               secondAverage_elliptic A G H a b j hΔ ht x]
             apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num : (0:ℝ) ≤ 1/4)).trans
             exact (mul_le_mul_of_nonneg_left (add_le_add hg hh) (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq (by unfold middleCost; ring)) (hε.trans ht.1))) (show IntervalIntegrable B volume ε 1 by
        apply ContinuousOn.intervalIntegrable_of_Icc hε1
        exact (continuousOn_const.mul (continuousOn_id.inv₀
          (fun t ht => (hε.trans_le ht.1).ne'))).mul continuousOn_const)
  rw [(show (∫ t in ε..(1:ℝ), B t) = middleCost*W*(-Real.log ε) by
      dsimp [B]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hε (by norm_num)]
      simp [one_div, Real.log_inv]
      ring)] at h
  change ‖scaledAverage 1 D.field x-scaledAverage ε D.field x‖ ≤ _ at h
  rw [scaledAverage_eq (by norm_num : (0:ℝ)<1), scaledAverage_eq hε, norm_sub_rev] at h
  exact h

/-- The three heat scales, with every term attached to the original field. -/
theorem elliptic_derivative_split (A G H : SmoothL2Field ℝ) a b j
    (hΔ : ∀ y, Δ A.field y = partialDerivative G.field a y-partialDerivative H.field b y)
    W (hG : ∀ y, ‖G.field y‖ ≤ W) (hH : ∀ y, ‖H.field y‖ ≤ W)
    x {ε} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖partialDerivative A.field j x‖ ≤
      lowCost*‖A.toLp‖ + middleCost*W*(-Real.log ε) + 3*ε^((1:ℝ)/4)*‖A.jetLp 3‖ := by
  have hh := derivative_high_remainder A j x hε
  have hm := derivative_elliptic_middle A G H a b j hΔ W hG hH x hε hε1
  have hl := average_field_first_bound A (axis j) x
  simp [axis_norm, mul_one] at hl
  let v := partialDerivative A.field j x
  let m := average ε (A.directionalField (axis j)).field x
  let l := average 1 (A.directionalField (axis j)).field x
  calc
    ‖v‖ = ‖(v-m)+(m-l)+l‖ := congrArg norm (show v = (v-m)+(m-l)+l by ring)
    _ ≤ (‖v-m‖+‖m-l‖)+‖l‖ := (norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      change ‖v-m‖ ≤ _ at hh
      change ‖m-l‖ ≤ _ at hm
      change ‖l‖ ≤ _ at hl
      linarith

end EulerWholeSpaceGaussian
