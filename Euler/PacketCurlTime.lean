module
public import Euler.CylinderTimeGradient
public import Euler.PacketPotentialRegularity
public import Euler.AnglePrimitiveBounds
public import Euler.AnglePrimitiveSpatialRegularity
public import Euler.ClassicalPressureCurl
public import Euler.CompactParameterIntegral
public import Euler.CylinderClassicalWordBounds
public import Euler.H6NonlinearProduct
public import Euler.H6PressureConstants
public import Euler.H6PressureInverse
public import Euler.HilbertCoerciveGevrey
public import Euler.IsometricActionCalculus
public import Euler.LpCylinderOrbit
public import Euler.LpCylinderPaths
public import Euler.LpDerivativeMap
public import Euler.MeanBoundaryTranslation
public import Euler.MeanCoefficientPath
public import Euler.MeanCoefficientTime
public import Euler.MeanCutoffTaylor
public import Euler.OperatorGevreyCalculus
public import Euler.PacketPiola
public import Euler.PacketPotentialMultiplier
public import Euler.ParameterSobolevLocal
public import Euler.ParameterWordLocal
public import Euler.ParameterWordProduct
public import Euler.SobolevJointEvaluation
public import Euler.SobolevRestriction
public import Euler.SobolevTranslationDifferentiation
public import Euler.TimeH1OperatorProduct
public import Euler.TransverseVariationalOperator
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Actual one-sided time differentiation of the packet's spatial curl corrector. -/

noncomputable section

namespace EulerPacketPiola

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerTransportDerivatives EulerCylinderSmoothOrbit
  EulerLpCylinderTranslation EulerVolterraConvolution EulerLiftedWeakDerivative EulerMeanBoundary
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  (T : ℝ) (hT : 0 ≤ T) (p f : C(Icc (0 : ℝ) T,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a f))
  (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

include hd

end EulerPacketPiola
