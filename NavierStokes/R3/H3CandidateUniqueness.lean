module

public import NavierStokes.R3.CompactComparisonBounds
public import NavierStokes.R3.H3PressureOrthogonality
public import NavierStokes.R3.H3CandidateStrong
public import NavierStokes.R3.H3WeakStrong

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators InnerProductSpace

namespace NavierStokesR3.H3Comparison
open scoped ContDiff Topology BigOperators InnerProductSpace

open ProblemStatement
open NavierStokes.ProblemStatement (pressureGradient spatialDerivative coordinateVector)
open NavierStokes.PeriodicIntegration (spatialPartial)
open NavierStokes.PeriodicUniqueness (slab spatial_smooth)

end NavierStokesR3.H3Comparison
