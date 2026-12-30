module
public import NavierStokes.R3.H3WeakStrong
public import NavierStokes.R3.H3CandidateStrong
public import NavierStokes.R3.H3PressureOrthogonality
public import NavierStokes.R3.CompactComparisonBounds
public import NavierStokes.R3.ComparisonFiniteEnergy
public import NavierStokes.R3.H3CompactCurve
public import NavierStokes.R3.H3DivCurlFourier
public import NavierStokes.R3.H3Energy
public import NavierStokes.R3.L2TimeDerivative
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators InnerProductSpace

namespace NavierStokesR3.H3Comparison

open ProblemStatement
open NavierStokes.ProblemStatement (pressureGradient spatialDerivative coordinateVector)
open NavierStokes.PeriodicIntegration (spatialPartial)
open NavierStokes.PeriodicUniqueness (slab spatial_smooth)

end NavierStokesR3.H3Comparison
