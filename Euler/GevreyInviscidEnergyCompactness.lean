module
public import Euler.ViscousCorrectionFamily
public import Euler.GevreyStabilityBudget
public import Euler.GevreyFamilyCompactness
public import Euler.GevreyEnergyPathLimit
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Actual strong inviscid compactness retaining the quantitative Gevrey metric energies. -/

noncomputable section

namespace EulerGevreyInviscidEnergyCompactness

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerGevreyMetricEstimate
  EulerQuadraticSource EulerPacketWeights EulerViscosityDefect EulerViscousCorrectionFamily
  EulerGevreyStabilityBudget EulerViscosityCauchy EulerSobolevCauchyInterpolation EulerSobolevPathLimits EulerCorrectionFamilyCompactness EulerGevreyFamilyCompactness EulerGevreyEnergyPathLimit
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited Sobolev normed-group instance for compactness. -/
local instance energyCompactnessSobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The inherited real Sobolev module instance for compactness. -/
local instance energyCompactnessSobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

end EulerGevreyInviscidEnergyCompactness
