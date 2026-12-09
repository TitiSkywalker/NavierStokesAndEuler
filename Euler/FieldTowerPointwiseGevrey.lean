module

public import Euler.GevreyRadiusReduction
public import Euler.FieldTowerRepresentative
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics
public import Euler.SobolevWordLevel

@[expose] public section

/-! Actual pointwise mixed derivatives from the finite weighted Sobolev
norms of one coherent field tower. No pointwise estimate is assumed. -/

noncomputable section

namespace EulerAllOrderCorrectionData.FieldTower

open Set MeasureTheory Finset EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerSpatialSobolevInverse EulerSobolevPointEvaluation
  EulerSobolevWordLevel EulerH6Pressure EulerStrongSmoothJet EulerMetricTransport
  EulerSobolevGevreyOperators EulerPacketWeights
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : FieldTower P T)

/-- The canonical representative has exactly the mixed derivative
represented by the genuine Sobolev word at any retained high order. -/
theorem pointField_wordAtLevel s q n hq hn
    w t x :
    iteratedFieldDerivative P w (A.pointField t) x =
      pointEvaluation P x (restrictOperator P hq
        (wordAtLevel P q n w hn (A.realization s t))) := by
  symm
  apply pointEvaluation_eq
  · simp [smoothField_continuous, iteratedFieldDerivative_smooth, A.pointField_smooth]
  · simp [A.value_eq, A.pointField_ae, wordAtLevel_ae, A.pointField_smooth]

/-- The sum of all mixed pointwise words is bounded by the actual
external Sobolev block, with a fixed base-order evaluation constant. -/
theorem pointField_wordSum_le_block s q n (hq : 3 ≤ q) (hn : n+q ≤ s)
    t x :
    (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (A.pointField t) x‖) ≤
      sobolevEmbeddingConstant P 3*blockNorm P (toJet P (A.realization s t)) q n := by
  calc
    _ ≤ ∑ w, sobolevEmbeddingConstant P 3*
        sobolevSize P (directions := standardDirection) q ((toJet P (A.realization s t)).word w) :=
      sum_le_sum fun w _ => (fun w ↦ show ‖iteratedFieldDerivative P w (A.pointField t) x‖ ≤
        sobolevEmbeddingConstant P 3*sobolevSize P (directions := standardDirection) q
          ((toJet P (A.realization s t)).word w) by
          rw [A.pointField_wordAtLevel s q n hq hn w t x]
          exact (representative_bound P
              (restrictOperator P hq (wordAtLevel P q n w hn (A.realization s t))) x).trans (mul_le_mul_of_nonneg_left (((restrictOperator_bound P hq (wordAtLevel P q n w hn (A.realization s t))).trans (norm_le_sumNorm P (wordAtLevel P q n w hn (A.realization s t)))).trans_eq (show sumNorm P (wordAtLevel P q n w hn (A.realization s t)) =
              sobolevSize P (directions := standardDirection) q ((toJet P (A.realization s t)).word w) by
              simp only [sumNorm_wordAtLevel, sobolevSize_eq P (SpatialJet.derivativeJet (toJet P (A.realization s t)) w hn)])) (sobolevEmbeddingConstant_nonneg P 3))) w
    _ = _ := by
      simp only [← mul_sum, blockNorm_eq_word_sizes (toJet P (A.realization s t)) hn]

/-- A genuine weighted Hq bound gives the literal pointwise Gevrey
estimate for every spatial/angular word, with radius reciprocal 1/ρ. -/
theorem pointField_wordSum_gevrey s q N n (hq : 3 ≤ q)
    (hns : n+q ≤ s) (hnN : n ≤ N) ρ C (hρ : 0 < ρ)
    t (hC : weightedNorm P q N ρ (A.realization s t) ≤ C)
    x :
    (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (A.pointField t) x‖) ≤
      (sobolevEmbeddingConstant P 3*C)*(ρ⁻¹)^n*(n.factorial : ℝ)^2 := by
  exact (show (∑ w, ‖iteratedFieldDerivative P w (A.pointField t) x‖) ≤
      (sobolevEmbeddingConstant P 3*C)/weight ρ n by
      apply (le_div_iff₀ (weight_pos hρ n)).2
      simpa [mul_comm] using (((fun (s q N n : ℕ) (hq : 3 ≤ q)
            (hns : n+q ≤ s) (hnN : n ≤ N) ρ (hρ : 0 < ρ)
            t x ↦ show weight ρ n*(∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (A.pointField t) x‖) ≤
              sobolevEmbeddingConstant P 3*weightedNorm P q N ρ (A.realization s t) by
            calc
              _ ≤ weight ρ n*(sobolevEmbeddingConstant P 3*blockNorm P (toJet P (A.realization s t)) q n) := (mul_le_mul_of_nonneg_left (A.pointField_wordSum_le_block s q n hq hns t x)
                  (weight_pos hρ n).le)
              _ = sobolevEmbeddingConstant P 3*(weight ρ n*blockNorm P (toJet P (A.realization s t)) q n) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum (s := range (N+1))
                  (fun j _ => mul_nonneg (weight_pos hρ j).le
                    (blockNorm_nonneg (q := q) (n := j) (toJet P (A.realization s t))))
                  (show n ∈ range (N+1) by simp; omega)) (sobolevEmbeddingConstant_nonneg P 3)) s q N n hq hns hnN ρ hρ t x).trans
          (mul_le_mul_of_nonneg_left hC (sobolevEmbeddingConstant_nonneg P 3)))).trans_eq (by rw [weight, div_div_eq_mul_div, inv_pow]; ring)

end EulerAllOrderCorrectionData.FieldTower
