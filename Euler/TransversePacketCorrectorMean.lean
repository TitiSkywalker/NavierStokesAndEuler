module
public import Euler.TransversePacketCorrector
public import Euler.CylinderCorrectorMeanZero
public import Euler.AnglePrimitiveMap
public import Euler.AnglePrimitiveTranslation
public import Euler.BoundedCoefficientJets
public import Euler.BoundedFieldTimeDerivative
public import Euler.ContinuousGramGevrey
public import Euler.CylinderAngleAverageTime
public import Euler.CylinderRawSupport
public import Euler.CylinderScalarAverage
public import Euler.DeformationTimeInverse
public import Euler.FiniteGradeTriangular
public import Euler.FrozenEvolutionGevrey
public import Euler.GevreyFixedShift
public import Euler.LinearDuhamelGevrey
public import Euler.LinearDuhamelNaturality
public import Euler.LinearFundamentalExistence
public import Euler.LpCylinderFullTime
public import Euler.LpCylinderRegularCoefficient
public import Euler.LpCylinderUnweightedForward
public import Euler.PacketCurlTime
public import Euler.PacketMajorantShift
public import Euler.PacketNormalTimeMap
public import Euler.PacketPeriodicPotential
public import Euler.PacketSlicedResidual
public import Euler.ParameterSobolevProductAt
public import Euler.ParameterSobolevProductGevrey
public import Euler.ParameterWordInverse
public import Euler.PeriodicDerivativeMean
public import Euler.SourceCylinderPressureRegularity
public import Euler.SourcePotentialTime
public import Euler.TimeLpCoefficientGevrey
public import Euler.TransverseForwardCoefficientGevrey
public import Euler.TransverseForwardRegularity
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Zero angular mean of the actual transverse potential, corrector, and time derivatives. -/

noncomputable section

namespace EulerTransversePacketProvider.Forcing

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerLpCylinderPaths EulerCylinderSmoothOrbit EulerCylinderAngleAverage
  EulerCylinderCorrectorMeanZero EulerPacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

end EulerTransversePacketProvider.Forcing
