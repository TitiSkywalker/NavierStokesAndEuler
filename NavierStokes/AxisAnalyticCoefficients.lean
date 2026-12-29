module
public import NavierStokes.AxisHolomorphic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Holomorphic radial coefficients with a common geometric bound -/

noncomputable section

open Set Metric Filter Complex
open scoped Topology
open NavierStokes.AxisCoefficientSpace NavierStokes.AxisWeightEstimates
open NavierStokes.AxisEvaluation NavierStokes.AxisHolomorphic

namespace NavierStokes.AxisJointAnalytic

end NavierStokes.AxisJointAnalytic
