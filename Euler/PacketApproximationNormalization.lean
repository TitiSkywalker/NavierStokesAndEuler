module

public import Euler.PacketFiniteFrequencyBounds
public import Euler.PacketTailNormalization
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Inverse-frame normalized approximation bounds are independent of truncation length. -/

noncomputable section

namespace EulerPacketCylinderField.CoefficientBudget

open EulerPacketProfileRecursion EulerParameterWordGevrey EulerPacketFiniteFrequency

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {C : CoefficientData P T O}
  (BC : CoefficientBudget C) {raw : VectorField} (G : Field P T raw)

theorem normalized_approximation_bound {R k B C₁ C₂}
    (hG : G.WordBound 6 R (k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3) 0)
    (hR : 0 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    (hk : 4 ≤ k) (hB0 : 0 ≤ B) (hB : B ≤ k^(1/100 : ℝ))
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ((C.inverse.multiply G).smul k).WordBound 6 R (BC.multiplierCost*(C₁+C₂+1)) 0 := by
  have hk0 : 0 ≤ k := by linarith
  have hi : 0 ≤ k⁻¹ := inv_nonneg.2 hk0
  exact (BC.normalized_inverse_bound G hG (show 0 ≤ k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3 by positivity) hRc k hk0).mono_amplitude hR ((show k*BC.multiplierCost*(k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3) =
      BC.multiplierCost*(k*(k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3)) by ring).trans_le (mul_le_mul_of_nonneg_left (normalized_low_high_le k B C₁ C₂ (by linarith) hC₂ (fourth_power_le_frequency k B (by linarith) hB0 hB))
      BC.multiplierCost_nonneg))

end EulerPacketCylinderField.CoefficientBudget
