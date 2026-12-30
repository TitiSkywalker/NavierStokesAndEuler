module
public import NavierStokes.R3.CompactEnergy
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import NavierStokes.R3.CompactForceBound
public import NavierStokes.R3.ScalarEnergyBound
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Compact whole-space energy balance at arbitrary viscosity

The dissipation is retained explicitly, so integrating the identity also
controls the total dissipation up to a possible singular time.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology BigOperators ContDiff InnerProductSpace

namespace NavierStokesR3.CompactEnergy

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicIntegration (spatialPartial)
open NavierStokes.PeriodicUniqueness

end NavierStokesR3.CompactEnergy
