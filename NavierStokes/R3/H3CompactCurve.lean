module
public import NavierStokes.R3.H3Curve
public import NavierStokes.R3.H3CompactHelpers
public import NavierStokes.R3.H3Continuity
public import NavierStokes.R3.H3UniformApproximation
public import NavierStokes.R3.ViscousEnergyBalance
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace NavierStokesR3.H3Comparison

open ProblemStatement H3Embedding H3Compact
open NavierStokes.PeriodicIntegration (spatialPartial)
open NavierStokes.PeriodicUniqueness (slab spatial_smooth)

end NavierStokesR3.H3Comparison
