module
public import Euler.FiniteMetricEnergy
import Euler.MetricHeatEnergy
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
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Finite-word viscous energy for the actual lifted transport and projected-pressure equation. -/

noncomputable section

namespace EulerCylinderViscousEnergy

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerLiftedPressure
  EulerMetricTransport EulerSpatialSobolevInverse EulerCylinderSobolev
  EulerMetricHeatEnergy EulerFiniteMetricEnergy
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The exact coefficient left after absorbing half the variable-metric heat dissipation. -/
def heatEnergyConstant (K : SmoothCoefficient period) (c : ℝ) : ℝ :=
  2 * (K.firstBound : ℝ) ^ 2 / c ^ 2

/-- The actual transport metric correction for a bounded lifted velocity. -/
def transportEnergyConstant (K : SmoothCoefficient period) (κ : ℝ) (m : Vector3) (B : ℝ≥0) : ℝ :=
  (1 / 2 : ℝ) * K.firstBound * ((|κ| + ‖m‖) * B)

end EulerCylinderViscousEnergy
