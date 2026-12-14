module
public import Euler.GevreyMetricEstimate
public import Euler.GevreyNonlinearEstimate
public import Euler.GevreyPressureComplete
public import Euler.GevreyUniformConstants
public import Euler.H5RealCylinderAlgebra
public import Euler.H6NonlinearPressure
public import Euler.H6PressureConstants
public import Euler.MildEquationBridge
public import Euler.NonlinearPressureLower
public import Euler.PressureCommutatorWeights
public import Euler.QuadraticHeatConstraint
public import Euler.QuadraticHeatLocal
public import Euler.ResolventCalculus
public import Euler.SmoothInequalityTransfer
public import Euler.SobolevNonlinearCompatibility
public import Euler.SobolevTranslationDifferentiation
public import Euler.UnshiftedPressure
public import Euler.VolterraUniqueness
public import Euler.WeightedForcingAlgebra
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

/-! The actual complete Euler forcing estimate in metric-energy variables. -/

noncomputable section

namespace EulerGevreyMetricEstimate

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerSobolevGevreyOperators EulerGevreyCorrectionForcing
  EulerH6Nonlinear EulerSobolevTransportCommutator EulerGevreyPressureTransport EulerSobolevCoefficientPressure
  EulerGevreyMetricComparison EulerWeightedCylinderEnergy EulerGevreyRestriction EulerGevreyOrderZero
  EulerGevreyCorrectionBound EulerGevreyNonlinearEstimate

variable (period : ℝ) [Fact (0 < period)]

end EulerGevreyMetricEstimate
