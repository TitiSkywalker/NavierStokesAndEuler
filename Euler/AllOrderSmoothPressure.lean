module
public import Euler.AllOrderPressureCoherence
public import Euler.GraphPressurePotential
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Smooth actual pressure and graph potentials of the constructed common inviscid correction. -/

noncomputable section

namespace EulerAllOrderSmoothPressure

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerAllOrderCorrectionData
  EulerAllOrderCorrectionBudget EulerAllOrderCorrectionFamily EulerAllOrderLiftedCorrection
  EulerAllOrderPressureCoherence EulerVolterraConvolution EulerMetricTransport
  EulerSmoothPressureRepresentative EulerGraphPressurePotential
open scoped Topology ContDiff

variable (period : ℝ) [Fact (0 < period)]

end EulerAllOrderSmoothPressure
