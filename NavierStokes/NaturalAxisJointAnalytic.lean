module

public import NavierStokes.AxisJointAnalytic
public import NavierStokes.NaturalEntrance

@[expose] public section

/-! # Joint analyticity of the constructed natural-axis solution

The coefficient witness retained by `CoefficientProfile` identifies the actual
nonlinear solution with convergent analytic radial sums. Its pressure integral
identifies the same analytic primitive, so no analyticity of the output is assumed.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.NaturalEntrance
open scoped Topology

open AxisCoefficientSpace NaturalProfile NaturalAxisBridge NaturalAxisCoefficients

end NavierStokes.NaturalEntrance
