module
public import Euler.CylinderGraphRealization
public import Euler.ClassicalPressureCurl
public import Euler.CylinderPathWords
public import Euler.CylinderTimeWords
public import Euler.H6NonlinearProduct
public import Euler.H6PressureConstants
public import Euler.H6PressureInverse
public import Euler.HilbertCoerciveGevrey
public import Euler.IsometricActionCalculus
public import Euler.LpBochnerRealization
public import Euler.LpCylinderOrbit
public import Euler.LpCylinderPaths
public import Euler.LpDerivativeMap
public import Euler.MeanBoundaryTranslation
public import Euler.MeanCoefficientPath
public import Euler.MeanCoefficientTime
public import Euler.MeanCutoffTaylor
public import Euler.OperatorGevreyCalculus
public import Euler.ParameterSobolevLocal
public import Euler.ParameterWordLocal
public import Euler.ParameterWordProduct
public import Euler.SobolevJointEvaluation
public import Euler.SobolevRestriction
public import Euler.SobolevTranslationDifferentiation
public import Euler.TimeH1OperatorProduct
public import Euler.TimeLpMap
public import Euler.TransverseVariationalOperator
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Tactic
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The graph trace estimate applies to the actual affine remainder in a
derivative quotient, with the same constants for all phase frequencies. -/

noncomputable section

namespace EulerCylinderGraphTrace

open Set MeasureTheory EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

end EulerCylinderGraphTrace
