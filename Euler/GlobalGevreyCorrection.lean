module

public import Euler.CorrectionMildEquation
public import Euler.GevreyPathNorm
public import Euler.PartialCorrectionBootstrap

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
