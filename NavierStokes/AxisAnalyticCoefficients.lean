module

public import NavierStokes.AxisHolomorphic
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-! # Holomorphic radial coefficients with a common geometric bound -/

noncomputable section

open Set Metric Filter Complex
open scoped Topology
open NavierStokes.AxisCoefficientSpace NavierStokes.AxisWeightEstimates
open NavierStokes.AxisEvaluation NavierStokes.AxisHolomorphic

namespace NavierStokes.AxisJointAnalytic
open scoped Topology

end NavierStokes.AxisJointAnalytic
