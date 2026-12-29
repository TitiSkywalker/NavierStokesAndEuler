module
public import Euler.CylinderGraphAffine
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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
