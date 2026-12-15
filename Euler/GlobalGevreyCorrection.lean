module
public import Euler.PartialCorrectionBootstrap
public import Euler.GevreyPathNorm
public import Euler.CorrectionMildEquation
public import Euler.GevreyContinuationNorm
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Actual global-in-time viscous correction from concrete Gevrey coefficient and residual budgets. -/

noncomputable section

namespace EulerGlobalGevreyCorrection

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerPartialCorrectionBootstrap
  EulerCorrectionContinuation EulerGevreyMetricEstimate EulerGevreyPathNorm EulerEnergyMetricPaths
  EulerQuadraticSource EulerPacketWeights
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

end EulerGlobalGevreyCorrection
