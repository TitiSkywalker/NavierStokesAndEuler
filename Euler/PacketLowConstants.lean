module

public import Euler.PacketFirstLowBounds
public import Euler.BasePacketSetup
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Euler.PacketGeometryLowBounds

@[expose] public section

/-! Fixed low-order constants are chosen before the stage and base scale.
Their slack absorbs the universal good-time and first-packet ratios. -/

noncomputable section

namespace EulerPacketLowConstants

open EulerBaseDatum EulerPacketFirstLowBounds EulerPacketGeometryLowBounds

def gradientConstant : ℝ := 8*(1+initialCoefficientCost+firstRatio+goodRatio)
def hessianConstant : ℝ := 8*(1+initialCoefficientCost+2*gradientConstant*(firstRatio+goodRatio))
def frameConstant : ℝ := 1+gradientConstant+hessianConstant

theorem gradient_properties : 4 ≤ gradientConstant ∧
    initialCoefficientCost+firstRatio+1 ≤ gradientConstant ∧ 4*goodRatio ≤ gradientConstant := by
  have h0 := initialCoefficientCost_nonneg
  have h1 := firstRatio_pos
  have h2 := goodRatio_pos
  unfold gradientConstant
  exact ⟨by linarith,by linarith,by linarith⟩

theorem gradient_nonneg : 0 ≤ gradientConstant := by grind [gradient_properties]

theorem hessian_properties : 4 ≤ hessianConstant ∧
    initialCoefficientCost+2*initialCoefficientCost*firstRatio+1 ≤ hessianConstant ∧
    8*gradientConstant*goodRatio ≤ hessianConstant := by
  have h0 := initialCoefficientCost_nonneg
  have h1 := firstRatio_pos
  have h0M := gradient_nonneg
  have hf := mul_le_mul_of_nonneg_right (show initialCoefficientCost ≤ gradientConstant by linarith only [(gradient_properties.2.1),h1]) h1.le
  have hff := mul_nonneg h0M h1.le
  have hfg := mul_nonneg h0M (goodRatio_pos).le
  unfold hessianConstant
  exact ⟨by linarith,by linarith,by linarith⟩

theorem hessian_nonneg : 0 ≤ hessianConstant := (by norm_num : (0 : ℝ) ≤ 4).trans hessian_properties.1

theorem frame_properties : 1 ≤ frameConstant ∧ gradientConstant ≤ frameConstant ∧
    gradientConstant^2+hessianConstant ≤ frameConstant^2 := by
  have hm := gradient_nonneg
  have hh := hessian_nonneg
  unfold frameConstant
  exact ⟨by linarith,by linarith,by nlinarith [sq_nonneg hessianConstant]⟩

theorem initial_bounds h e (hh : 1 ≤ h) (he : e ≤ 1) :
    initialCoefficientCost+h*firstRatio+e ≤ gradientConstant*h ∧
    initialCoefficientCost+2*initialCoefficientCost*(h*firstRatio)+e ≤ hessianConstant*h := by
  constructor <;> linarith only [(mul_le_mul_of_nonneg_left hh (initialCoefficientCost_nonneg)),(mul_le_mul_of_nonneg_right gradient_properties.2.1 (zero_le_one.trans hh)),(mul_le_mul_of_nonneg_right hessian_properties.2.1 (zero_le_one.trans hh)),hh,he]

end EulerPacketLowConstants
