module

public import Euler.GevreyMetricEstimate

@[expose] public section

/-! The actual complete Euler forcing estimate in metric-energy variables. -/

noncomputable section

namespace EulerGevreyMetricEstimate

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerSobolevGevreyOperators EulerGevreyCorrectionForcing
  EulerH6Nonlinear EulerSobolevTransportCommutator EulerGevreyPressureTransport EulerSobolevCoefficientPressure
  EulerGevreyMetricComparison EulerWeightedCylinderEnergy EulerGevreyRestriction EulerGevreyOrderZero
  EulerGevreyCorrectionBound EulerGevreyNonlinearEstimate

variable (period : ℝ) [Fact (0 < period)]

end EulerGevreyMetricEstimate
