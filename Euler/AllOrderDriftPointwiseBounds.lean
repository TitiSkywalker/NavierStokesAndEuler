module
public import Euler.AllOrderDriftGraph
public import Euler.AllOrderDriftPressureBounds
public import Euler.FieldTowerPointwiseGevrey
public import Euler.CorrectionAssemblyPressureParity
public import Euler.CorrectionAssemblyTime
public import Euler.DriftGlobalInviscidGevrey
public import Euler.FieldTowerCanonicalGraph
public import Euler.FieldTowerGraphDerivative
public import Euler.FieldTowerTimeRestriction
public import Euler.GevreyRadiusReduction
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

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
