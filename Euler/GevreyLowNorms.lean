module

public import Euler.GevreyMetricComparison
public import Euler.GevreyTransportCommutator
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Fin
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
open Finset

@[expose] public section

/-! Fixed-base pointwise and metric-loss control by actual finite Gevrey norms. -/

noncomputable section

namespace EulerGevreyLowNorms

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerJetProductBounds EulerPacketWeights
  EulerSobolevGevreyOperators EulerBaseWordMetric EulerFiniteMetricEnergy EulerWeightedCylinderEnergy
  EulerGevreyMetricComparison EulerSobolevTransportCommutator
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Monotonicity in the fixed base Sobolev index. -/
theorem weightedNorm_mono {s p q} (hpq : p ≤ q) N ρ (hρ : 0 < ρ)
    (u : SobolevSpace period s) : weightedNorm period p N ρ u ≤ weightedNorm period q N ρ u := by
  apply sum_le_sum
  intro n _
  apply mul_le_mul_of_nonneg_left _ (weight_pos hρ n).le
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega : p+1 ≤ q+1))
    (fun r _ _ => (levelNorm_nonneg (toJet period u) : 0 ≤ levelNorm period (toJet period u) (n+r)))

/-- The actual pointwise bound has a constant depending only on the fixed base order six, never on the external cutoff. -/
theorem value_ae_weighted {s} N (hs : 6 ≤ s) ρ (hρ : 0 < ρ)
    (u : SobolevSpace period s) :
    ∀ᵐ x ∂liftMeasure period, ‖value period u x‖ ≤ sobolevEmbeddingConstant period 6 * weightedNorm period 6 N ρ u := by
  filter_upwards [(value_ae_bound period (by norm_num : 3 ≤ 6) (restrictOperator period hs u))] with x hx
  rw [value_restrictOperator] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left ((fun {s q : ℕ} N (hq : q ≤ s) ρ (hρ : 0 < ρ)
      u ↦ show ‖restrictOperator period hq u‖ ≤ weightedNorm period q N ρ u by
      exact (show ‖restrictOperator period hq u‖ ≤ blockNorm period (toJet period u) q 0 by
          simp only [blockNorm_zero_eq_size (toJet period u) hq]
          rw [(show sobolevSize period (directions := standardDirection) q (value period u) =
              sumNorm period (restrictOperator period hq u) by rw [sumNorm_eq_jet, ← sobolevSize_eq period (toJet period (restrictOperator period hq u)), value_restrictOperator])]
          exact norm_le_sumNorm period _).trans (show blockNorm period (toJet period u) q 0 ≤ weightedNorm period q N ρ u by
              simpa [weight, weightedNorm] using (single_le_sum (s := range (N+1))
                  (fun n _ => mul_nonneg (weight_pos hρ n).le (show 0 ≤ blockNorm period (toJet period u) q n from blockNorm_nonneg _))
                  (show 0 ∈ range (N+1) by simp)))) N hs ρ hρ u)
    (sobolevEmbeddingConstant_nonneg period 6))

/-- The actual derivative-loss Sobolev sum is controlled by metric roots with only the fixed base-order constant. -/
theorem weightedLoss_metric_lower {s} q N hN ρ (hρ : 0 < ρ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) c (hc : 0 < c)
    (hK : ∀ v, c^2*‖v‖^2 ≤ ⟪K v,v⟫_ℝ) :
    weightedLoss period q N ρ u ≤ (Real.sqrt (Fintype.card (BaseWord q) : ℝ)/c) *
      weightedMetricLoss ρ (fun I => I.1.val) K (energyValues period q N hN u) := by
  rw [(fun {s : ℕ} (q N : ℕ) hN ρ
      K (u : SobolevSpace period s) ↦ show weightedMetricLoss ρ (fun I => I.1.val) K (energyValues period q N hN u) =
        ∑ n : Fin (N+1), (n.val : ℝ)*weight ρ n.val * ∑ w : Fin n.val → Fin 4,
          baseWordMetricNorm period K (SpatialJet.derivativeJet (q := q) (toJet period u) w
            (by have := n.isLt; omega)) by simp [weightedMetricLoss, Fintype.sum_sigma, mul_sum, energyValues, baseWordMetricNorm]), weightedLoss, ← Fin.sum_univ_eq_sum_range, mul_sum]
  apply sum_le_sum
  intro n _
  exact (mul_le_mul_of_nonneg_left
      (blockNorm_metric_lower period (q := q) (n := n.val) u (by have := n.isLt; omega) K c hc hK)
      (mul_nonneg (Nat.cast_nonneg n.val) (weight_pos hρ n.val).le)).trans_eq (by ring)

end EulerGevreyLowNorms
