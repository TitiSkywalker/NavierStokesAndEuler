import Euler.GevreyInviscidEnergyCompactness
import Euler.CorrectionLimitEquation
import Euler.InviscidSobolevEvolution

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
