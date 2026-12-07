module

public import NavierStokes.R3.H3Curve

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace NavierStokesR3.H3Comparison
open scoped ContDiff Topology

open ProblemStatement H3Embedding H3Compact
open NavierStokes.PeriodicIntegration (spatialPartial)
open NavierStokes.PeriodicUniqueness (slab spatial_smooth)

end NavierStokesR3.H3Comparison
