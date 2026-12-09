module

public import Euler.PacketInitialScaleSummability
public import Euler.PacketUniversalFrequency
public import Euler.ParentNormalPacketParameters
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! The same normal-stage frequency comparison also supplies the
parent-label and physical support-scale inequalities for the child flow. -/

noncomputable section

namespace EulerNormalPacketParameters

open Real EulerPacketLowConstants EulerParentPacketParameterCaps EulerPacketUniformSource
  EulerPacketSourceFrequency EulerPacketSourceParameterScales EulerPacketUniformFrequencyScales
  EulerPacketSourceScaleChoice EulerPacketSourceScaleSequence

theorem exponential_le_envelope J (hJ : 1 ≤ J) C X c
    (hX : 1 ≤ X) (hc : c ≤ 320) n :
    exp (c*predecessorExponent J X n) ≤ envelope J C X n := by
  apply (exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (predecessorExponent_nonneg J hJ X hX n))).trans
  convert (le_mul_of_one_le_left (exp_pos (320*predecessorExponent J X n)).le (one_le_mul_of_one_le_of_one_le ((show 1 ≤ sourceConstant C by
        unfold sourceConstant EulerPacketParameterEnvelope.constant
        linarith only [(boundaryConstant_pos gradientConstant gradient_nonneg),(terminalCap_one),(show 0 ≤ (2*C)^10 by positivity)]))
      (polynomialFactor_one J hJ X hX n))) using 1
  unfold envelope parameterEnvelope polynomialFactor predecessorExponent
  ring

theorem secondary_frequency_guards J D (hJ : 2 ≤ J) C X K
    (hX : 1 ≤ X) n
    (hbase : X^D ≤ exp (X/((J-1 : ℕ) : ℝ)^4))
    (hK : K ≤ previousFrequency J D X n^80)
    (hcost : (frequencySpec C).cost J (scaleSequence J X) n ≤ 1)
    (hk : 1 ≤ frequency J X n) :
    K ≤ frequency J X n ∧ (supportScale J X n)⁻¹ ≤ (frequency J X n)^(3/4 : ℝ) := by
  have hA := (fun hJ ↦ show envelope J C X n ≤ smallPower (frequency J X n) by
      have hE := (show 1 ≤ envelope J C X n by
          simpa [zero_mul,exp_zero] using (exponential_le_envelope J hJ C X 0 hX (by norm_num) n))
      exact ((show envelope J C X n ≤ (envelope J C X n)^(frequencyPower+1) by simpa [pow_one] using pow_le_pow_right₀ hE (Nat.le_add_left 1 frequencyPower)).trans (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hE) _) (le_add_of_nonneg_right frequencyConstant_pos.le : 1 ≤ 1+frequencyConstant))).trans (guard_of_cost_le J (1+frequencyConstant) (sourceConstant C) 320
          (add_pos_of_pos_of_nonneg zero_lt_one frequencyConstant_pos.le) (sourceConstant_pos C)
          20 1000 (frequencyPower+1) (theta/100) (by norm_num [theta]) X n hcost)) (by omega)
  constructor
  · have hb := smallPower_le_power (frequency J X n) 1 hk (by norm_num [theta])
    simpa [rpow_one] using ((show K ≤ envelope J C X n by
        exact ((show K ≤ previousFrequency J D X n^(80 : ℝ) by simpa [rpow_ofNat] using hK).trans (previousFrequency_power_le J D hJ X 80 hX (by norm_num) hbase n)).trans (exponential_le_envelope J (by omega) C X 80 hX (by norm_num) n)).trans hA).trans hb
  · exact (((show (supportScale J X n)⁻¹ ≤ envelope J C X n by
      calc
        _ = exp (scaleSequence J X n/((J+n : ℕ) : ℝ)^(7/2 : ℝ)) := by
          unfold supportScale
          rw [← exp_neg]
          congr 1
          ring
        _ ≤ exp (predecessorExponent J X n) := exp_le_exp.2
          (EulerPacketInitialScale.current_real_power_le_previous J hJ X hX n 3 (7/2) (by norm_num))
        _ ≤ _ := by
          simpa [one_mul] using exponential_le_envelope J (by omega) C X 1 hX (by norm_num) n)).trans hA).trans
      (smallPower_le_power (frequency J X n) (3/4) hk (by norm_num [theta]))

end EulerNormalPacketParameters
