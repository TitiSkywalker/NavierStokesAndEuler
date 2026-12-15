module
public import Euler.SobolevPointEvaluation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
public import Euler.SobolevCoefficientPressure
public import Euler.SobolevRestriction
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Pointwise evaluation of actual smooth coefficient multiplication in finite cylinder Sobolev spaces. -/

noncomputable section

namespace EulerSobolevPointMultiplication

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevCoefficientPressure EulerSobolevPointEvaluation
  EulerMetricTransport

variable (period : ℝ) [Fact (0 < period)]

/-- Bounded evaluation of a genuine Sobolev coefficient product equals the literal pointwise matrix product. -/
theorem pointEvaluation_coefficient {q : ℕ} (hq : 3 ≤ q) (G : SmoothCoefficient period)
    (K : CoefficientJet period standardDirection q G) (u : SobolevSpace period q)
    (x : LiftDomain period) :
    pointEvaluation period x (restrictOperator period hq (coefficientSobolevOperator period K u)) =
      G.coefficient x (pointEvaluation period x (restrictOperator period hq u)) := by
  apply pointEvaluation_eq period x _
    (fun y => G.coefficient y (pointEvaluation period y (restrictOperator period hq u)))
  · exact (smoothField_continuous period G.coefficient G.smooth).clm_apply
      (representative_continuous period (restrictOperator period hq u))
  · simp only [value_restrictOperator, coefficientSobolevOperator_value]
    filter_upwards [G.operator_ae (value period u),
      representative_ae period (restrictOperator period hq u)] with y hG hu
    exact hG.trans (congrArg (G.coefficient y) hu)

end EulerSobolevPointMultiplication
