module
public import Euler.GevreyInviscidEnergyCompactness
public import Euler.CorrectionLimitEquation
public import Euler.InviscidSobolevEvolution
public import Euler.GevreyEnergyPathLimit
public import Euler.GevreyFamilyCompactness
public import Euler.InjectivePathDerivative
public import Euler.SobolevCauchyInterpolation
public import Euler.SobolevL2Stability
public import Euler.SquaredMetricStability
public import Euler.ViscousSourcePathLimit
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Whole-interval inviscid correction retaining quantitative Gevrey bounds and its actual finite-Sobolev pressure equation. -/

noncomputable section

namespace EulerGlobalInviscidGevrey

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerGevreyMetricEstimate
  EulerQuadraticSource EulerPacketWeights EulerGevreyInviscidEnergyCompactness EulerCorrectionLimitEquation EulerVolterraConvolution
  EulerInviscidSobolevEvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

end EulerGlobalInviscidGevrey
