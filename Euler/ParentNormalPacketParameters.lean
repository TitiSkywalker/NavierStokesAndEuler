module

public import Euler.ParentForwardUniformCosts
public import Euler.ParentInitializedUniformCosts
public import Euler.ParentPacketParameterCaps
public import Euler.PacketLowConstants
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
public import Euler.PacketUniformFrequencyScales

@[expose] public section

/-! The actual normal-stage source size is controlled by one fixed
envelope. This includes the chosen terminal coordinate and canonical
boundary coefficient, with the polynomial first shear retained. -/

noncomputable section

namespace EulerNormalPacketParameters

open Real EulerPacketLowConstants EulerParentPacketParameterCaps
  EulerPacketUniformFrequencyScales EulerPacketUniformSource EulerPacketSourceFrequency
  EulerPacketSourceScaleChoice EulerPacketSourceScaleSequence EulerPacketSourceParameterScales

def terminalCap : ℝ := 1+terminalConstant gradientConstant hessianConstant
def sourceConstant (C : ℝ) : ℝ :=
  EulerPacketParameterEnvelope.constant C (boundaryConstant gradientConstant) terminalCap

theorem terminalCap_one : 1 ≤ terminalCap := by
  unfold terminalCap
  linarith only [(terminalConstant_nonneg gradientConstant hessianConstant hessian_nonneg)]

theorem sourceConstant_pos C : 0 < sourceConstant C :=
  EulerPacketParameterEnvelope.constant_pos C (boundaryConstant gradientConstant) terminalCap
    (boundaryConstant_pos gradientConstant gradient_nonneg).le (zero_le_one.trans terminalCap_one)

def envelope (J : ℕ) (C X : ℝ) (n : ℕ) : ℝ := parameterEnvelope J (sourceConstant C) 320 20 1000 X n

def frequencySpec (C : ℝ) : CostSpec :=
  frequencyCostSpec (1+frequencyConstant) (sourceConstant C) 320
    (by have h := frequencyConstant_pos; linarith) (sourceConstant_pos C)
    20 1000 (frequencyPower+1) (theta/100) (by norm_num [theta])

theorem previousShear_one J (hJ : 1 ≤ J) X (hX : 1 ≤ X) n :
    1 ≤ previousShear J X n := by
  cases n with
  | zero => exact one_le_pow₀ hX
  | succ n =>
    apply one_le_exp
    exact div_nonneg (zero_le_one.trans (sequence_one_le J hJ X hX n)) (by positivity)

theorem frequency_guard J C X P n
    (hP : 1 ≤ P) (hPE : P ≤ envelope J C X n)
    (hcost : (frequencySpec C).cost J (scaleSequence J X) n ≤ 1) :
    frequencyConstant*P^frequencyPower ≤ smallPower (frequency J X n) := by
  have hE : 1 ≤ envelope J C X n := hP.trans hPE
  apply le_trans _ (guard_of_cost_le J (1+frequencyConstant) (sourceConstant C) 320
      (by have h := frequencyConstant_pos; linarith) (sourceConstant_pos C)
      20 1000 (frequencyPower+1) (theta/100) (by norm_num [theta]) X n hcost)
  have hC := frequencyConstant_pos.le
  calc
    _ ≤ frequencyConstant*(envelope J C X n)^frequencyPower := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hP) hPE frequencyPower) hC
    _ ≤ (1+frequencyConstant)*(envelope J C X n)^(frequencyPower+1) :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one) (pow_le_pow_right₀ hE (Nat.le_add_right frequencyPower 1))
        (pow_nonneg (zero_le_one.trans hE) _) (add_nonneg zero_le_one hC)

end EulerNormalPacketParameters

namespace EulerParentPacketFrames.LabelData

open Set Real EulerSmoothLimit EulerTransverseFrameCoordinates EulerTransversePacketProvider
  EulerPacketSourceGeometry EulerPacketSourceScales EulerPacketSourceScaleChoice
  EulerPacketSourceScaleSequence EulerPacketBaseGuardScales EulerPacketLowConstants
  EulerParentPacketParameterCaps EulerNormalPacketParameters

variable {A : Parent} (L : LabelData A) (H : LowBounds A)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : Space) (hm : ‖m‖=1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set Space) (hsupport : IsCompact support)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < A.T)
  (P : ParentFrame (A.transverseData m hm R support hsupport) τ)
  (G : Guards hτ hτT P (A.historyOn H m hm R support hsupport τ hτ hτT))

theorem normalParameterSize_bound J D (hJ : 2 ≤ J) C X (hC : 1 ≤ C) (hX : 1 ≤ X)
    n Ti TiTotal
    (hbaseH : X^1000 ≤ exp (X/((J-1 : ℕ) : ℝ)^7))
    (hbaseK : X^D ≤ exp (X/((J-1 : ℕ) : ℝ)^4))
    (hK : L.K ≤ previousFrequency J D X n^80)
    (hTi : Ti ≤ 12/baseHorizon J X) (hTiTotal : TiTotal ≤ 12/baseHorizon J X)
    (hBc : H.Bc ≤ gradientConstant*X^1000+2)
    (hL : H.L=EulerMeanHarmonic.boundaryLocalizationC1*H.Bc+1)
    (hM : G.CM=gradientConstant) (hH : G.CH=hessianConstant)
    (hΘ : P.horizon ≤ sourceTheta J C (scaleSequence J X) n)
    (hδ : G.δ=spike J X n) (hh : G.hchild=shear J X n)
    (hshear : P.shear=previousShear J X n) :
    L.geometryParameterSize H m hm R support hsupport τ hτ hτT P G Ti TiTotal G.terminal ≤
      envelope J C X n := by
  have hA : 1 ≤ P.shear := hshear.symm ▸ previousShear_one J (by omega) X hX n
  have hB := L.selected_terminal_bound m hm R support hsupport G hA
  rw [hM,hH] at hB
  change EulerParentInitializedRadius.parameterSize L.K Ti TiTotal (560*P.horizon^10/P.epsilon)
    H.L G.δ ‖G.terminal‖+G.hchild ≤ _
  rw [hδ,hh]
  exact (EulerPacketParameterEnvelope.source_size_le J D hJ X hX
      C (boundaryConstant gradientConstant) terminalCap 80 320 hC
      (boundaryConstant_pos gradientConstant gradient_nonneg).le (zero_le_one.trans terminalCap_one)
      (by norm_num) (by norm_num) (by norm_num) 4 (by norm_num) hbaseH hbaseK n
      L.K Ti TiTotal (560*P.horizon^10/P.epsilon) H.L ‖G.terminal‖ P.horizon P.epsilon⁻¹
      (zero_le_one.trans L.K_one) (by simpa [rpow_ofNat] using hK)
      hTi hTiTotal (boundary_parameter_bound gradientConstant H.Bc H.L X hX hBc hL) (hB.trans
          (mul_le_mul_of_nonneg_right (by unfold terminalCap; linarith) (pow_nonneg (zero_le_one.trans L.K_one) _)) : ‖G.terminal‖ ≤ terminalCap*L.K^4) (zero_le_one.trans G.horizon_lower) hΘ
      (inv_nonneg.2 G.epsilon_pos.le) (show P.epsilon⁻¹ ≤ 2*previousShear J X n by
          rw [← hshear]
          exact P.epsilon_inv_le_twice_shear G.coupling_lower hA) (by rw [div_eq_mul_inv]))

end EulerParentPacketFrames.LabelData
