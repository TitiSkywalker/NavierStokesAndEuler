module

public import Euler.GevreyMetricEstimate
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
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Actual metric-energy growth coefficients bounded uniformly for artificial viscosities at most one. -/

noncomputable section

namespace EulerGevreyGrowthCoefficient

open EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerCylinderSobolevSpace
  EulerCylinderViscousEnergy EulerWeightedCylinderEnergy EulerGevreyMetricEstimate
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The viscosity-uniform constant part of the actual metric growth coefficient. -/
def growthBase (K : SmoothCoefficient period) (K' : LiftL2 period →L[ℝ] LiftL2 period) (c : ℝ) : ℝ :=
  (‖K'‖+2*heatEnergyConstant period K c)/(2*c^2)

/-- The exact slope of the actual metric growth coefficient with respect to the velocity bound. -/
def growthSlope (K : SmoothCoefficient period) (κ : ℝ) (m : Vector3) (c : ℝ) : ℝ :=
  (K.firstBound : ℝ)*(|κ|+‖m‖)/(2*c^2)

/-- Artificial viscosity contributes no unbounded constant to the actual energy estimate as it tends to zero. -/
theorem viscousGrowth_uniform K K'
    κ m c ν B (hν : ν ≤ 1) :
    viscousGrowthCoefficient period K K' κ m c ν B ≤ growthBase period K K' c+growthSlope period K κ m c*B := (div_le_div_of_nonneg_right (show ‖K'‖+2*transportEnergyConstant period K κ m B+2*ν*heatEnergyConstant period K c ≤
      ‖K'‖+2*transportEnergyConstant period K κ m B+2*heatEnergyConstant period K c by linarith only [(mul_le_mul_of_nonneg_right hν (show 0 ≤ heatEnergyConstant period K c by unfold heatEnergyConstant; positivity))]) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg c))).trans_eq (by unfold growthBase growthSlope transportEnergyConstant; ring)

/-- Its NNReal coercion is exactly the intended positive metric-energy majorant. -/
theorem metricVelocityBound_coe c B X (hc : 0 < c) (hB : 0 ≤ B) (hX : 0 ≤ X) :
    (metricVelocityBound period c B X : ℝ) = sobolevEmbeddingConstant period 6*(B+metricAmplification c*X) := Real.coe_toNNReal _ (mul_nonneg (sobolevEmbeddingConstant_nonneg period 6)
    (add_nonneg hB (mul_nonneg (le_trans zero_le_one (metricAmplification_one_le hc)) hX)))

/-- One positive constant absorbs every derived scalar growth coefficient while preserving the signed radius term. -/
theorem absorb_scalar_coefficients g0 g1 f0 f1 f2 d r X Y B R C
    (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hf0 : 0 ≤ f0) (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hC : 1+g0+g1+f0+f1+f2+d ≤ C) (b : ℝ) :
    (g0+g1*X)*X+b*Y+(f0*r+f1*X+f2*X^2+d*R*(B+X)*Y) ≤
      C*(X+X^2+r)+(b+C*R*(B+X))*Y := by
  linarith only [(mul_le_mul_of_nonneg_right (show f0 ≤ C by linarith) hr),(mul_le_mul_of_nonneg_right (show g0+f1 ≤ C by linarith) hX),(mul_le_mul_of_nonneg_right (show g1+f2 ≤ C by linarith) (sq_nonneg X)),(mul_le_mul_of_nonneg_right (show d ≤ C by linarith) (mul_nonneg (mul_nonneg hR (add_nonneg hB hX)) hY))]

end EulerGevreyGrowthCoefficient
