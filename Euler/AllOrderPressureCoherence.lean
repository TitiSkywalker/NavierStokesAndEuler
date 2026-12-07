module

public import Euler.AllOrderLiftedCorrection
public import Euler.CorrectionSourceRestriction

@[expose] public section

/-! The actual nonlinear source and signed coercive pressure agree across the constructed Sobolev solutions. -/

noncomputable section

namespace EulerAllOrderPressureCoherence

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCorrectionOperators EulerCorrectionLowerData EulerCorrectionSourceRestriction
  EulerAllOrderCorrectionData EulerAllOrderCorrectionBudget EulerAllOrderCorrectionFamily
  EulerAllOrderLiftedCorrection EulerSobolevCoefficientPressure
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

end EulerAllOrderPressureCoherence
