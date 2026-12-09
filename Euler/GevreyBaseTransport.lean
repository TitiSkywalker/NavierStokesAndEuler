module

public import Euler.GevreyLowNorms
public import Euler.SobolevBaseCommutator
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Fin
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Finset

@[expose] public section

/-! Summation of the actual base transport commutators with no external-cutoff constant. -/

noncomputable section

namespace EulerGevreyBaseTransport

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerH6Pressure EulerPacketWeights EulerSobolevGevreyOperators EulerBaseWordMetric EulerFiniteMetricEnergy
  EulerWeightedCylinderEnergy EulerGevreyMetricComparison EulerSobolevWordLevel EulerSobolevBaseCommutator
  EulerBaseTransportL2 EulerGevreyLowNorms

variable (period : ℝ) [Fact (0 < period)]

/-- Exact external-word expansion of the actual Gevrey Sobolev sum. -/
theorem weighted_word_sums {s} q N (hN : N+q ≤ s) ρ (u : SobolevSpace period s) :
    (∑ I : ExternalWord N, weight ρ I.1.val * sumNorm period
      (wordAtLevel period q I.1.val I.2 (by have := I.1.isLt; omega) u)) = weightedNorm period q N ρ u := by
  simp only [Fintype.sum_sigma, weightedNorm, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro n _
  rw [blockNorm_baseWords period u (by have := n.isLt; omega : n.val+q ≤ s), mul_sum]
  apply sum_congr rfl
  intro w _
  rw [sumNorm_wordAtLevel]

/-- The literal base transport forcing at every external and base derivative word. -/
def baseTransportForcing {s : ℕ} (N : ℕ) (hN : N+6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) : ExternalWord N → BaseWord 6 → LiftL2 period := fun I a =>
  baseCommutator period a.1.val (by have := a.1.isLt; omega) a.2 L hL
    (restrictOperator period (by omega : 7 ≤ s+1) u)
    (wordAtLevel period 7 I.1.val I.2 (by have := I.1.isLt; omega : I.1.val+7 ≤ s+1) v)

/-- The actual weighted base transport forcing has no external derivative loss or cutoff-dependent coefficient. -/
theorem baseTransportForcing_weighted_bound {s} N hN
    ρ (hρ : 0 < ρ) L hL
    (u v : SobolevSpace period (s+1)) :
    weightedForcingSum ρ (fun I => I.1.val) (baseTransportForcing period N hN L hL u v) ≤
      (5461*baseTransportConstant period)*weightedNorm period 6 N ρ u*weightedNorm period 6 N ρ v := by
  have h := sum_le_sum (s := (univ : Finset (ExternalWord N))) (fun I _ =>
    mul_le_mul_of_nonneg_left ((fun {s : ℕ} N hN
      L hL
      (u v : SobolevSpace period (s+1)) I ↦ show familyNorm (baseTransportForcing period N hN L hL u v I) ≤
        (5461*baseTransportConstant period) * sumNorm period (restrictOperator period (by omega : 6 ≤ s+1) u) *
          sumNorm period (wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega : I.1.val+6 ≤ s+1) v) by
        exact (familyNorm_le_sum_norm _).trans ((sum_le_sum (s := (univ : Finset (BaseWord 6))) (fun a _ => (fun a ↦ show ‖baseTransportForcing period N hN L hL u v I a‖ ≤
            baseTransportConstant period * sumNorm period (restrictOperator period (by omega : 6 ≤ s+1) u) *
              sumNorm period (wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega : I.1.val+6 ≤ s+1) v) by
            have h := baseCommutator_bound period a.1.val (by have := a.1.isLt; omega) a.2 L hL
              (restrictOperator period (by omega : 7 ≤ s+1) u)
              (wordAtLevel period 7 I.1.val I.2 (by have := I.1.isLt; omega : I.1.val+7 ≤ s+1) v)
            rw [restrictOperator_comp, (fun {s p q n : ℕ} hq w hp
              (u : SobolevSpace period s) ↦ show restrictOperator period hq (wordAtLevel period p n w hp u) = wordAtLevel period q n w (by omega) u by
                apply value_injective period
                simp only [value_restrictOperator, wordAtLevel_value])] at h
            apply h) a)).trans_eq (by
          simp only [sum_const, card_univ, card_baseWord_six, nsmul_eq_mul]
          ring))) N hN L hL u v I) (weight_pos hρ I.1.val).le)
  rw [(show (∑ I : ExternalWord N, weight ρ I.1.val *
      ((5461*baseTransportConstant period)*sumNorm period (restrictOperator period (by omega : 6 ≤ s+1) u)*
        sumNorm period (wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega) v))) =
      (5461*baseTransportConstant period)*sumNorm period (restrictOperator period (by omega : 6 ≤ s+1) u)*weightedNorm period 6 N ρ v by
      rw [← weighted_word_sums period 6 N (by omega : N+6 ≤ s+1) ρ v, mul_sum]
      exact sum_congr rfl (fun I _ => by ring))] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((fun {s q : ℕ} (hq : q ≤ s) N ρ (hρ : 0 < ρ)
      u ↦ show sumNorm period (restrictOperator period hq u) ≤ weightedNorm period q N ρ u by
        rw [(show sumNorm period (restrictOperator period hq u) = blockNorm period (toJet period u) q 0 by
            rw [blockNorm_zero_eq_size (toJet period u) hq, sumNorm_eq_jet, ← sobolevSize_eq period (toJet period (restrictOperator period hq u)), value_restrictOperator])]
        simpa [weight, weightedNorm] using (single_le_sum (s := range (N+1))
            (fun n _ => mul_nonneg (weight_pos hρ n).le (show 0 ≤ blockNorm period (toJet period u) q n from blockNorm_nonneg _))
            (show 0 ∈ range (N+1) by simp))) (by omega : 6 ≤ s+1) N ρ hρ u)
    (mul_nonneg (by norm_num) (baseTransportConstant_nonneg period))) (weightedNorm_nonneg period 6 N ρ hρ v))

end EulerGevreyBaseTransport
