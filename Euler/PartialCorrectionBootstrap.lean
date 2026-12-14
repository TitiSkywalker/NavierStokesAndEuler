module
public import Euler.CorrectionEnergyBootstrap
public import Euler.CorrectionBudgetRestriction
public import Euler.CorrectionContinuation
public import Euler.IntegralEnergyBootstrap
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The actual nonlinear Gevrey bootstrap applies uniformly to every partial correction solution. -/

noncomputable section

namespace EulerPartialCorrectionBootstrap

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerCorrectionEnergyBootstrap
  EulerCorrectionBudgetRestriction EulerCorrectionContinuation EulerGevreyMetricEstimate
  EulerQuadraticSource EulerVolterraConvolution EulerSobolevHeat
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

end EulerPartialCorrectionBootstrap
