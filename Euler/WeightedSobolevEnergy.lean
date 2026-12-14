module
public import Euler.SobolevViscousEnergy
public import Euler.WeightedCylinderEnergy
public import Euler.H6NonlinearProduct
public import Euler.H6PressureConstants
public import Euler.H6PressureInverse
public import Euler.SobolevTranslationDifferentiation
public import Euler.SobolevTransport
public import Euler.WeightedRootLimit
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Tactic
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Exact signed Gevrey integral energy for actual finite-Sobolev viscous solutions. -/

noncomputable section

namespace EulerWeightedSobolevEnergy

open MeasureTheory Set Real InnerProductSpace EulerLiftedGradientSpace EulerLiftedPressure
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerCylinderSobolevSpace EulerMetricEnergyEvolution
  EulerMetricHeatEnergy EulerFiniteMetricEnergy EulerCylinderViscousEnergy EulerWeightedRootLimit
  EulerPacketWeights EulerWeightedEnergy EulerWeightedCylinderEnergy EulerSobolevMetricTransport
  EulerSobolevViscousEnergy
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

end EulerWeightedSobolevEnergy
