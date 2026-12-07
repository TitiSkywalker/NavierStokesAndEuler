module

public import Euler.ViscosityDefect
public import Euler.GlobalGevreyCorrection

@[expose] public section

/-! A genuine uniformly bounded viscous approximation family with a uniformly vanishing PDE viscosity term. -/

noncomputable section

namespace EulerViscousCorrectionFamily

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerGevreyMetricEstimate
  EulerQuadraticSource EulerPacketWeights EulerGlobalGevreyCorrection EulerViscosityDefect
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

end EulerViscousCorrectionFamily
