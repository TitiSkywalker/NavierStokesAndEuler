module

public import Euler.PacketBaseGuardScales
public import Euler.BasePacketUniformCosts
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
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
open EulerPacketInitializedOutputCost

@[expose] public section

/-! The manuscript's literal first-packet scales have a fixed monomial
frequency cost. The exponent and coefficient do not depend on J or X. -/

noncomputable section

namespace EulerBaseDatum

open Real Filter EulerPacketBaseGuardScales EulerPacketUniformSource EulerPacketSourceFrequency

def firstFrequencyConstant : ℝ := frequencyConstant*(7+solutionLabelConstant)^frequencyPower
def firstFrequencyPower : ℕ := 1010*frequencyPower

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- This remaining threshold depends only on the fixed base exponent,
not on a parent or on a stage of the subsequent induction. -/
theorem first_frequency_guard_eventually J (hJ : 1 ≤ J) (D : ℕ)
    (hD : (firstFrequencyPower : ℝ) < (D : ℝ)*(theta/100)) :
    ∀ᶠ X in atTop,
      uniformConstant*
        (profileEnvelope (firstParameterSize (baseHorizon J X) (X^(-1010 : ℝ)) (X^1000)))^
          uniformPower ≤ smallPower (X^D) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (_root_.tendsto_rpow_atTop (sub_pos.2 hD : 0 < (D : ℝ)*(theta/100)-(firstFrequencyPower : ℝ))).eventually_ge_atTop firstFrequencyConstant] with X hX hC
  have hXp := zero_lt_one.trans_le hX
  apply ((fun J hJ X (hX : 1 ≤ X) ↦ show uniformConstant*
        (profileEnvelope (firstParameterSize (baseHorizon J X) (X^(-1010 : ℝ)) (X^1000)))^
          uniformPower ≤ firstFrequencyConstant*X^firstFrequencyPower by
      have hA := zero_lt_one.trans_le hX
      have hp := (firstParameterSize_bounds (baseHorizon J X) (X^(-1010 : ℝ)) (X^1000)
        (baseHorizon_pos J hJ hA) (rpow_pos_of_pos hA _) (pow_nonneg hA.le _)).1
      apply (frequency_bound _ hp).trans
      calc
        _ ≤ frequencyConstant*((7+solutionLabelConstant)*X^1010)^frequencyPower := by
          apply mul_le_mul_of_nonneg_left _ frequencyConstant_pos.le
          exact pow_le_pow_left₀ (zero_le_one.trans hp) ((show firstParameterSize (baseHorizon J X) (X^(-1010 : ℝ)) (X^1000) ≤
          (7+solutionLabelConstant)*X^1010 by
              have hX0 := zero_le_one.trans hX
              have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
              have hK := solutionLabelConstant_one
              unfold firstParameterSize
              rw [(show (X^(-1010 : ℝ))⁻¹=X^1010 by
                  rw [rpow_neg hX0,inv_inv]
                  norm_num only [rpow_ofNat])]
              linarith only [(show (baseHorizon J X)⁻¹ ≤ X^498 by
                  unfold baseHorizon
                  rw [mul_inv_rev,rpow_neg hX0,inv_inv]
                  norm_num only [rpow_ofNat]
                  exact (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (show 1 ≤ 6*(J : ℝ)^2 by nlinarith) : (6*(J : ℝ)^2)⁻¹ ≤ 1) (pow_nonneg hX0 498)).trans_eq (mul_one _)).trans (pow_le_pow_right₀ hX (by norm_num) : X^498 ≤ X^1010),(pow_le_pow_right₀ hX (by norm_num) : X^1000 ≤ X^1010),(show 4+solutionLabelConstant ≤ (4+solutionLabelConstant)*X^1010 by simpa [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hX : (1 : ℝ) ≤ X^1010) (by linarith : 0 ≤ 4+solutionLabelConstant))])) _
        _ = _ := by
          unfold firstFrequencyConstant firstFrequencyPower
          rw [mul_pow,← pow_mul]
          ring) J hJ X hX).trans
  calc
    _ ≤ X^((D : ℝ)*(theta/100)-(firstFrequencyPower : ℝ))*X^firstFrequencyPower :=
      mul_le_mul_of_nonneg_right hC (pow_nonneg hXp.le _)
    _ = X^((D : ℝ)*(theta/100)) := by
      rw [← rpow_natCast X firstFrequencyPower,← rpow_add hXp]
      congr 1
      ring
    _ = smallPower (X^D) := by
      unfold smallPower
      rw [rpow_mul hXp.le,rpow_natCast]

end EulerBaseDatum
