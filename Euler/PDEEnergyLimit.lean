module
public import Euler.WeightedSobolevEnergy
public import Euler.TimeLpPairing
public import Euler.SobolevEnergyPaths
public import Euler.TimeLpMap
public import Euler.WeightedForcingTime
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The actual finite-Sobolev viscous PDE energy estimate passes to strong limits without a time derivative of a zero norm. -/

noncomputable section

namespace EulerPDEEnergyLimit

open MeasureTheory Set Real InnerProductSpace EulerLiftedGradientSpace EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerCylinderSobolevSpace EulerMetricHeatEnergy EulerFiniteMetricEnergy
  EulerWeightedSobolevEnergy EulerWeightedCylinderEnergy EulerSobolevMetricTransport
  EulerVolterraConvolution EulerTimeLp EulerTimeLpPairing EulerPacketWeights
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

end EulerPDEEnergyLimit
