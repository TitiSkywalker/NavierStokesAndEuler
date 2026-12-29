module
public import Euler.TimeLpStrongOperators
public import Euler.TimeLpMultiplier
public import Euler.HeatRegularizedPaths
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Strong actual heat approximation and time-dependent operator commutators in Bochner Sobolev spaces. -/

noncomputable section

namespace EulerSobolevTimeRegularization

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerHeatRegularizedPaths EulerTimeLp
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

end EulerSobolevTimeRegularization
