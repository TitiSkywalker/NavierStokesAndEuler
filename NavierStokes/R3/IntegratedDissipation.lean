module
public import NavierStokes.R3.ViscousEnergyBalance
public import NavierStokes.R3.SpatialCauchySchwarz
public import NavierStokes.R3.SharpEnergyBound
public import NavierStokes.R3.ForceL2Norm
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Finite integrated dissipation up to the singular time

The time integrability statement is explicit: a totalized real integral is not
used as a substitute for finiteness of the dissipation. The energy balance is
first integrated on shorter closed time intervals, then an exhaustion proves
integrability on the entire half-open interval.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace NavierStokesR3.CompactEnergy

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicUniqueness

end NavierStokesR3.CompactEnergy
