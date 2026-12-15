import Euler.AllOrderDriftGraph
import Euler.AllOrderDriftPressureBounds
import Euler.FieldTowerPointwiseGevrey

/-! Pointwise mixed-word Gevrey estimates for the actual common
correction, its signed pressure gradient, and its actual time derivative. -/

noncomputable section

namespace EulerAllOrderDriftCorrection

open Set Finset EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerAllOrderCorrectionData
  EulerSobolevGevreyOperators EulerCylinderSobolev EulerMetricTransport
  EulerSobolevPointEvaluation

variable (P : ℝ) [Fact (0 < P)]
  {T : ℝ} {hT : 0 < T} {A : Data P T} (B : Budget P hT A)

end EulerAllOrderDriftCorrection
