module

public import Euler.AllOrderCorrectionBudget
public import Euler.GevreyStabilityBudget

@[expose] public section

/-! One concrete stability budget compares every finite realization of the same prescribed data. -/

noncomputable section

namespace EulerAllOrderCorrectionBudget

open MeasureTheory Set EulerLiftedGradientSpace EulerLiftedPressure EulerCylinderSobolevSpace
  EulerCorrectionOperators EulerCorrectionEnergyData EulerAllOrderCorrectionData
  EulerCorrectionStabilityBudget EulerGevreyStabilityBudget

variable (period : ℝ) [Fact (0 < period)]

end EulerAllOrderCorrectionBudget
