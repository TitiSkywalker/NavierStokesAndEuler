module
public import NavierStokes.AxisAnalyticCoefficients
public import NavierStokes.CauchyRestriction
public import Mathlib.Analysis.Complex.Liouville
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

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
