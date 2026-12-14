module
public import NavierStokes.JointResidualLimits
public import NavierStokes.LocalScaleGeometry
public import NavierStokes.AnnularEndpoint
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import NavierStokes.AlignedProfileSpectralCone
public import NavierStokes.BlowupImplication
public import NavierStokes.EdgeWeightJets
public import NavierStokes.HeatTailHistoryLimits
public import NavierStokes.NaturalCore
public import NavierStokes.PhysicalCopyBounds
public import NavierStokes.SimilarityApproach
public import NavierStokes.TailGaugePotential
public import NavierStokes.ZerothStressIdentity
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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

open ProblemStatement
open JointResidualLimits (AwayExtensions)

end NavierStokes.LocalJetBounds
