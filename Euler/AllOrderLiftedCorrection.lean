module
public import Euler.AllOrderCorrectionFamily
public import Euler.ClassicalDivergence
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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
