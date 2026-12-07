module

public import Euler.CylinderGraphAffine

@[expose] public section

/-! A genuine cylinder L² time derivative, together with its genuine angular
derivative, remains a genuine spatial L² derivative on every fixed phase graph. -/

noncomputable section

namespace EulerCylinderGraphTrace

open Set MeasureTheory Filter EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives
open scoped ContDiff Topology

variable (P : ℝ) [Fact (0 < P)]

end EulerCylinderGraphTrace
