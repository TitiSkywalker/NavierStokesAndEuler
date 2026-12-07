module

public import Euler.ClassicalDivergence
public import Euler.AllOrderCorrectionFamily

@[expose] public section

/-! A common actual lifted inviscid correction with genuine jets of every order and smooth spatial representatives. -/

noncomputable section

namespace EulerAllOrderLiftedCorrection

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerAllOrderCorrectionData
  EulerAllOrderCorrectionBudget EulerAllOrderCorrectionFamily EulerVolterraConvolution
  EulerMetricTransport EulerLiftedCurl EulerSmoothPressureRepresentative EulerClassicalDivergence EulerTransportDerivatives
  EulerGevreyMetricEstimate
open scoped Topology ContDiff

variable (period : ℝ) [Fact (0 < period)]

end EulerAllOrderLiftedCorrection
