module

public import Euler.GevreyGrowthCoefficient
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Fixed continuous majorants for metric growth; no time continuity of arbitrary bound witnesses is required. -/

noncomputable section

namespace EulerGevreyGrowthCoefficient

open EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerCylinderSobolevSpace
  EulerCylinderViscousEnergy EulerWeightedCylinderEnergy EulerGevreyMetricEstimate

/-- A fixed bound for the metric derivative and viscosity contribution. -/
def growthBudgetBase (c D L : ℝ) : ℝ := (D+4*L^2/c^2)/(2*c^2)

/-- A fixed bound for the velocity-dependent metric transport slope. -/
def growthBudgetSlope (c L : ℝ) : ℝ := 2*L/(2*c^2)

variable (period : ℝ) [Fact (0 < period)]

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- The metric PDE growth is bounded by a fixed affine function of the actual metric energy. -/
theorem viscousGrowth_fixed_metric K K'
    κ m c ν D L B X (hc : 0 < c)
    (hν : ν ≤ 1) (hκ : |κ| ≤ 1) (hm : ‖m‖ ≤ 1)
    (hD : ‖K'‖ ≤ D) (hL : (K.firstBound : ℝ) ≤ L) (hB : 0 ≤ B) (hX : 0 ≤ X) :
    viscousGrowthCoefficient period K K' κ m c ν (metricVelocityBound period c B X) ≤
      growthBudgetBase c D L+growthBudgetSlope c L*sobolevEmbeddingConstant period 6*B+
        (growthBudgetSlope c L*sobolevEmbeddingConstant period 6*metricAmplification c)*X := by
  have h := (fun K K'
      κ m (c ν D L : ℝ) B
      (hν : ν ≤ 1) (hκ : |κ| ≤ 1) (hm : ‖m‖ ≤ 1)
      (hD : ‖K'‖ ≤ D) (hL : (K.firstBound : ℝ) ≤ L) ↦ show viscousGrowthCoefficient period K K' κ m c ν B ≤ growthBudgetBase c D L+growthBudgetSlope c L*B by
      exact (viscousGrowth_uniform period K K' κ m c ν B hν).trans
        (add_le_add ((fun K K'
          (c D L : ℝ) (hD : ‖K'‖ ≤ D) (hL : (K.firstBound : ℝ) ≤ L) ↦ show growthBase period K K' c ≤ growthBudgetBase c D L by
            unfold growthBase growthBudgetBase heatEnergyConstant
            apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) (sq_nonneg c))
            calc
              _ = ‖K'‖+4*(K.firstBound : ℝ)^2/c^2 := by ring
              _ ≤ _ := add_le_add hD (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show (K.firstBound : ℝ)^2 ≤ L^2 by nlinarith [K.firstBound.coe_nonneg]) (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg c))) K K' c D L hD hL)
          (mul_le_mul_of_nonneg_right ((fun K κ m
          (c L : ℝ) (hκ : |κ| ≤ 1) (hm : ‖m‖ ≤ 1) (hL : (K.firstBound : ℝ) ≤ L) ↦ show growthSlope period K κ m c ≤ growthBudgetSlope c L by
              unfold growthSlope growthBudgetSlope
              apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) (sq_nonneg c))
              linarith only [(mul_le_mul hL (add_le_add hκ hm) (add_nonneg (abs_nonneg κ) (norm_nonneg m)) (K.firstBound.coe_nonneg.trans hL : 0 ≤ L))]) K κ m c L hκ hm hL) B.coe_nonneg))) K K' κ m c ν D L (metricVelocityBound period c B X) hν hκ hm hD hL
  rw [metricVelocityBound_coe period c B X hc hB hX] at h
  exact h.trans_eq (by ring)

end EulerGevreyGrowthCoefficient
