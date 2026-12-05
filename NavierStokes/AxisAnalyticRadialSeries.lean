import NavierStokes.AxisAnalyticCoefficients
import NavierStokes.CauchyRestriction

/-! # A convergent radial series in a Banach space of parameter-disk functions -/

noncomputable section

open Set Metric Filter Complex
open scoped Topology
open NavierStokes.AxisCoefficientSpace NavierStokes.AxisWeightEstimates
open NavierStokes.AxisEvaluation NavierStokes.AxisHolomorphic NavierStokes.CauchyRestriction

namespace NavierStokes.AxisJointAnalytic

section Geometric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

end Geometric

end NavierStokes.AxisJointAnalytic
