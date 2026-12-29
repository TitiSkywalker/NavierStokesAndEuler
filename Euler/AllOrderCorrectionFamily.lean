module
public import Euler.AllOrderCorrectionStability
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Constructed compatible inviscid corrections at every finite Sobolev order. -/

noncomputable section

namespace EulerAllOrderCorrectionFamily

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerCorrectionOperators EulerCorrectionEnergyData EulerAllOrderCorrectionData
  EulerAllOrderCorrectionBudget EulerCorrectionStabilityBudget EulerCorrectionLowerData
  EulerInviscidCorrectionCompatibility EulerGevreyMetricEstimate EulerVolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

end EulerAllOrderCorrectionFamily
