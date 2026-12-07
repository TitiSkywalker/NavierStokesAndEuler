module

public import NavierStokes.LocalScaleGeometry
public import NavierStokes.AnnularEndpoint
public import Mathlib.Analysis.Normed.Group.Bounded
public import NavierStokes.JointResidualLimits

@[expose] public section

/-!
# Uniform local jet bounds up to the terminal slice

Actual smooth extensions at each nonsingular terminal point provide compatible
limits of every derivative. Compactness turns those local bounds into one bound
on any compact spacetime set avoiding the singular point.
-/

noncomputable section

open Set Filter Bornology
open scoped Topology ContDiff

namespace NavierStokes.LocalJetBounds
open scoped Topology ContDiff

open ProblemStatement
open JointResidualLimits (AwayExtensions)

end NavierStokes.LocalJetBounds
