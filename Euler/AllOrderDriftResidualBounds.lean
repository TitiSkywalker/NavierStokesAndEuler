module

public import Euler.AllOrderDriftPressureBounds
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
open Real

@[expose] public section

/-! The smaller-radius estimates also retain the actual residual envelope. -/

noncomputable section

namespace EulerAllOrderDriftCorrection

open Set Finset EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerAllOrderCorrectionData
  EulerCorrectionOperators EulerGevreyMetricEstimate EulerSobolevGevreyOperators
  EulerGevreyRadiusReduction EulerGevreyCorrectionSourceBounds

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The quantitative envelope delivered by the actual finite solver. -/
def Budget.residualEnvelope (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q)
    (t : Icc (0 : ℝ) T) : ℝ :=
  2*(B.spatial q hq).full.residual*exp (3*B.growthCoefficient*t.val)

theorem Budget.residualEnvelope_nonneg (B : Budget period hT A)
    q hq t :
    0 ≤ B.residualEnvelope period q hq t := by
  have h := (B.spatial q hq).full.residual_pos
  unfold residualEnvelope
  positivity

theorem Budget.residualEnvelope_le_target (B : Budget period hT A)
    q hq t :
    B.residualEnvelope period q hq t ≤ B.delta/2 := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left t.property.2 (show 0 ≤ 3*B.growthCoefficient by have := B.growth_pos period; positivity)))
    (show 0 ≤ 2*(B.spatial q hq).full.residual by have := (B.spatial q hq).full.residual_pos; positivity)).trans
      (B.small q hq)

/-- The fixed polynomial cost when the solver's residual envelope is retained. -/
def Budget.residualSourceCost (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q) : ℝ :=
  let S := (B.spatial q hq).full
  sourceBound period S.B0 S.B1 S.A0 S.A2 1
    (metricAmplification B.metric.c) ((8/B.initialRadius)*metricAmplification B.metric.c)

private theorem sourceBound_residual (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    let S := (B.spatial q hq).full
    sourceBound period S.B0 S.B1 S.A0 S.A2 S.residual
        (metricAmplification B.metric.c*B.residualEnvelope period q hq t)
        ((8/B.initialRadius)*(metricAmplification B.metric.c*B.residualEnvelope period q hq t)) ≤
      B.residualSourceCost period q hq*B.residualEnvelope period q hq t := by
  have hμ : 0 ≤ metricAmplification B.metric.c := zero_le_one.trans (metricAmplification_one_le B.metric.c_pos)
  have hG := (B.growth_pos period).le
  have ht0 := t.property.1
  have hr0 := (B.spatial q hq).full.residual_pos.le
  convert (sourceBound_scaling period (B0 := (B.spatial q hq).full.B0)
      (B1 := (B.spatial q hq).full.B1) (A0 := (B.spatial q hq).full.A0)
      (B.spatial q hq).full.A2_nonneg hμ (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) B.radius_pos.le) hμ) (B.residualEnvelope_nonneg period q hq t) ((B.residualEnvelope_le_target period q hq t).trans (by have := B.delta_le_one; linarith) : B.residualEnvelope period q hq t ≤ 1) (show (B.spatial q hq).full.residual ≤ B.residualEnvelope period q hq t by
          have hm := mul_le_mul_of_nonneg_left (one_le_exp_iff.2 (by positivity) : 1 ≤ exp (3*B.growthCoefficient*t.val)) (show 0 ≤ 2*(B.spatial q hq).full.residual by positivity)
          dsimp [Budget.residualEnvelope]
          linarith)) using 1
  · congr 1 <;> ring
  · rfl

end EulerAllOrderDriftCorrection
