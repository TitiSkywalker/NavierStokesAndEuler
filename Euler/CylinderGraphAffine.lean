module

public import Euler.CylinderGraphRealization

@[expose] public section

/-! The graph trace estimate applies to the actual affine remainder in a
derivative quotient, with the same constants for all phase frequencies. -/

noncomputable section

namespace EulerCylinderGraphTrace

open Set MeasureTheory EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

end EulerCylinderGraphTrace
