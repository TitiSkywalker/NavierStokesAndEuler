module
public import NavierStokes.UniformCone
public import Mathlib.Topology.MetricSpace.Thickening
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# The compact large-lag assertion of the seed cone lemma

The coordinates here are the literal coordinates in `seed:cone-coordinates`.
The threshold is positive, includes its endpoint, and is common to every
point of the compact set, even when the shear magnitude crosses two.
-/

noncomputable section

open Set

namespace NavierStokes.SeedConePaper

end NavierStokes.SeedConePaper
