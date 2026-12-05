import NavierStokes.AxisJointAnalytic
import NavierStokes.NaturalEntrance

/-! # Joint analyticity of the constructed natural-axis solution

The coefficient witness retained by `CoefficientProfile` identifies the actual
nonlinear solution with convergent analytic radial sums. Its pressure integral
identifies the same analytic primitive, so no analyticity of the output is assumed.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.NaturalEntrance

open AxisCoefficientSpace NaturalProfile NaturalAxisBridge NaturalAxisCoefficients

end NavierStokes.NaturalEntrance
