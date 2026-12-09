module

public import Euler.GaussianHeatTotal
public import Euler.SobolevSmoothing
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-! The actual Gaussian cylinder heat semigroup on the complete Sobolev scale. -/

noncomputable section

namespace EulerSobolevHeat

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevSmoothing EulerGaussianCylinderHeat
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine cylinder heat semigroup lifted to the complete Sobolev space. -/
def heatOperator (q : ℕ) (v : ℝ≥0) : SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  liftOperator period q (cylinderHeat period v) (cylinderHeat_translation period v)

/-- Every Sobolev derivative coordinate evolves by the actual L² heat semigroup. -/
@[simp]
theorem heatOperator_apply {q} v u w :
    (heatOperator period q v u).val w = cylinderHeat period v (u.val w) := rfl

/-- The heat semigroup is contractive in every complete Sobolev norm. -/
theorem heatOperator_bound {q} v u :
    ‖heatOperator period q v u‖ ≤ ‖u‖ := by
  change ‖(heatOperator period q v u).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2
  intro w
  exact (cylinderHeat_norm_le period v _).trans (word_norm_le period u w)

/-- The underlying L² field evolves by exactly the original heat operator. -/
@[simp]
theorem heatOperator_value {q} v u :
    value period (heatOperator period q v u) = cylinderHeat period v (value period u) := rfl

/-- Zero variance is the identity on the complete Sobolev space. -/
@[simp]
theorem heatOperator_zero {q} u : heatOperator period q 0 u = u := by aesop

/-- The actual Sobolev heat operators obey the semigroup law. -/
theorem heatOperator_semigroup {q} v w u :
    heatOperator period q v (heatOperator period q w u) = heatOperator period q (v + w) u := by
  apply value_injective period
  simp [heatOperator_value, cylinderHeat_semigroup]

/-- Strong heat continuity holds in every complete Sobolev norm, including at zero variance. -/
theorem heatOperator_continuous {q} u :
    Continuous (fun v => heatOperator period q v u) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  exact cylinderHeat_continuous period (u.val w)

/-- The explicit parabolic derivative constant of the Gaussian heat operator. -/
def heatDerivativeConstant (v : ℝ≥0) : ℝ := gaussianAbsMoment 1 / Real.sqrt (v : ℝ)

/-- The Gaussian derivative constant is nonnegative. -/
theorem heatDerivativeConstant_nonneg v : 0 ≤ heatDerivativeConstant v :=
  div_nonneg (gaussianAbsMoment_nonneg 1) (Real.sqrt_nonneg _)

/-- Positive-time heat smoothing is a genuine bounded map between successive Sobolev levels. -/
def heatGain (q : ℕ) (v : ℝ≥0) (hv : 0 < v) :
    SobolevSpace period q →L[ℝ] SobolevSpace period (q + 1) :=
  gainOperator period (cylinderHeat period v) (heatDerivativeConstant v)
    (fun i f => cylinderHeat_one_derivative period hv f i) q
    (heatDerivativeConstant_nonneg v) (cylinderHeat_translation period v)

/-- The derivative-gaining map has exactly the actual L² heat output. -/
@[simp]
theorem heatGain_value {q} v hv u :
    value period (heatGain period q v hv u) = cylinderHeat period v (value period u) :=
  gain_value period _ _ _ _ u

/-- Actual Gaussian smoothing gains one Sobolev derivative, uniformly in the Sobolev order. -/
theorem heatGain_bound {q} v hv u :
    ‖heatGain period q v hv u‖ ≤ max 1 (heatDerivativeConstant v) * ‖u‖ := (gain_bound period (cylinderHeat period v) (heatDerivativeConstant v)
      (fun i f => cylinderHeat_one_derivative period hv f i) (heatDerivativeConstant_nonneg v)
      (cylinderHeat_translation period v) u).trans (mul_le_mul_of_nonneg_right (max_le_max (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => by simpa using cylinderHeat_norm_le period v f) : ‖cylinderHeat period v‖ ≤ 1) le_rfl) (norm_nonneg u))

/-- Truncating the gained derivative gives the ordinary Sobolev heat action. -/
theorem truncate_heatGain {q} v hv u :
    truncateOperator period q (heatGain period q v hv u) = heatOperator period q v u := by
  apply value_injective period
  simp [value_truncateOperator, heatGain_value, heatOperator_value]

end EulerSobolevHeat
